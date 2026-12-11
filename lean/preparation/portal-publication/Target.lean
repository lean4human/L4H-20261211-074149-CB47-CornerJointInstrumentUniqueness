import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∀ (U : Matrix.unitaryGroup (Fin d) ℂ),
      let Mat := Matrix (Fin d) (Fin d) ℂ
      let basis : Mat := (U : Matrix (Fin d) (Fin d) ℂ)
      let eye : Mat := 1
      let dim : ℂ := d
      let Q : Fin d → Mat := fun x =>
        basis * Matrix.single x x (1 : ℂ) * Matrix.conjTranspose basis
      let meter : Fin d → Mat := fun x => (1 / (dim - 1)) • (eye - Q x)
      let channel : Mat → Mat := fun ρ =>
        (1 / (dim ^ 2 - 1)) • ((dim * Matrix.trace ρ) • eye - ρ)
      let corner : Fin d → Mat → Mat := fun x ρ =>
        (1 / (dim ^ 2 - 1)) •
          ((1 / (dim - 2)) • (Q x * ρ + ρ * Q x - ρ) +
           (1 / ((dim - 1) * (dim - 2))) •
             ((∑ z : Fin d, Matrix.trace (ρ * Q z) • Q z) -
               (dim * Matrix.trace (ρ * Q x)) • Q x) +
           ((dim / (dim - 1)) * Matrix.trace (ρ * (eye - Q x))) • eye)
      let root : ℂ := Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / dim)
      let W : Fin d → Fin d → Mat := fun a b =>
        basis * (show Mat from fun i j => if i = a + j then root ^ (b.val * j.val) else 0) *
          Matrix.conjTranspose basis
      let choi : (Mat →ₗ[ℂ] Mat) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        fun T p q => T (Matrix.single p.2 q.2 (1 : ℂ)) p.1 q.1
      ∀ (covariantOnly : Bool) (J : Fin d → (Mat →ₗ[ℂ] Mat)),
        ((∀ x, (choi (J x)).PosSemidef) ∧
          (∀ ρ : Mat, (∑ x : Fin d, J x ρ) = channel ρ) ∧
          (∀ (x : Fin d) (ρ : Mat), Matrix.trace (J x ρ) = Matrix.trace (ρ * meter x)) ∧
          (covariantOnly = true →
            ∀ (a b z : Fin d) (ρ : Mat),
              W a b * J z ρ * Matrix.conjTranspose (W a b) =
                J (a + z) (W a b * ρ * Matrix.conjTranspose (W a b)))) ↔
        (∀ (x : Fin d) (ρ : Mat), J x ρ = corner x ρ)
