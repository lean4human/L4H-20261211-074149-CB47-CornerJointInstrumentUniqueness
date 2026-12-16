import Mathlib

namespace CornerWitness

open Matrix
open scoped ComplexOrder BigOperators

abbrev I := Fin 3
abbrev Mat := Matrix I I ℂ
abbrev Map := Mat →ₗ[ℂ] Mat
abbrev Choi := Matrix (I × I) (I × I) ℂ

def conjugation (K : Mat) : Map :=
  (LinearMap.mulLeft ℂ K) ∘ₗ (LinearMap.mulRight ℂ Kᴴ)

theorem conjugation_apply (K X : Mat) :
    conjugation K X = K * X * Kᴴ := by
  change K * (X * Kᴴ) = _
  rw [Matrix.mul_assoc]

def choi (T : Map) : Choi := fun p q => T (Matrix.single p.2 q.2 (1:ℂ)) p.1 q.1

theorem choi_conjugation (K : Mat) :
    choi (conjugation K) = Matrix.vecMulVec (fun p : I × I => K p.1 p.2)
      (star (fun p : I × I => K p.1 p.2)) := by
  ext p q
  unfold choi
  rw [conjugation_apply,Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Matrix.vecMulVec]

theorem choi_conjugation_positive (K : Mat) : (choi (conjugation K)).PosSemidef := by
  rw [choi_conjugation]
  exact Matrix.posSemidef_vecMulVec_self_star _

def diagonalSigns (x : I) : I → ℂ := fun i =>
  if i=x then 0 else if i=x+1 then 1 else -1

def diagonalTerm (x : I) : Map := conjugation (Matrix.diagonal (diagonalSigns x))

def transferTerm (i j : I) : Map := conjugation (Matrix.single i j 1)

noncomputable def weight (x i j : I) : ℝ :=
  if j=x ∨ i=j then 0
  else if j=2 ∧ i≠2 ∧ x≠2 then
    if i=x then 1/4 else 1/8
  else 3/16

noncomputable def instrument (x : I) : Map :=
  ((1/8:ℝ):ℂ) • diagonalTerm x +
    ∑ i : I, ∑ j : I, (weight x i j : ℂ) • transferTerm i j

theorem weight_nonneg (x i j : I) : 0 ≤ weight x i j := by
  unfold weight
  split_ifs <;> norm_num

theorem choi_instrument_positive (x : I) : (choi (instrument x)).PosSemidef := by
  have he : choi (instrument x) =
      ((1/8:ℝ):ℂ) • choi (diagonalTerm x) +
        ∑ i : I, ∑ j : I, (weight x i j : ℂ) • choi (transferTerm i j) := by
    ext p q
    simp [choi,instrument,Matrix.sum_apply]
  rw [he]
  apply Matrix.PosSemidef.add
  · exact (choi_conjugation_positive _).smul (Complex.zero_le_real.mpr (by norm_num))
  · apply Matrix.posSemidef_sum
    intro i hi
    apply Matrix.posSemidef_sum
    intro j hj
    exact (choi_conjugation_positive _).smul (Complex.zero_le_real.mpr (weight_nonneg x i j))

theorem diagonalTerm_apply (x i j : I) (X : Mat) :
    diagonalTerm x X i j = diagonalSigns x i * X i j * star (diagonalSigns x j) := by
  unfold diagonalTerm
  rw [conjugation_apply]
  simp [Matrix.mul_apply,Matrix.diagonal_apply,eq_comm]

theorem transferTerm_apply (i j a b : I) (X : Mat) :
    transferTerm i j X a b = Matrix.single i i (X j j) a b := by
  unfold transferTerm
  rw [conjugation_apply]
  simp

theorem instrument_apply (x a b : I) (X : Mat) :
    instrument x X a b =
      (((1/8:ℝ):ℂ) * (diagonalSigns x a * X a b * star (diagonalSigns x b))) +
      ∑ i : I, ∑ j : I, (weight x i j : ℂ) * Matrix.single i i (X j j) a b := by
  simp [instrument,Matrix.sum_apply,diagonalTerm_apply,transferTerm_apply]

theorem instrument_total (X : Mat) :
    (∑ x : I, instrument x X) =
      (1/(3^2-1):ℂ) • ((3 * Matrix.trace X) • (1:Mat) - X) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [instrument_apply,diagonalSigns,weight,Matrix.single_apply,Matrix.one_apply,
      Fin.sum_univ_three,Matrix.trace] <;> norm_num <;> ring

theorem instrument_meter (x : I) (X : Mat) :
    Matrix.trace (instrument x X) =
      Matrix.trace (X * ((1/(3-1):ℂ) • ((1:Mat) - Matrix.single x x (1:ℂ)))) := by
  fin_cases x <;>
    simp [instrument_apply,diagonalSigns,weight,Matrix.single_apply,Matrix.one_apply,
      Matrix.mul_apply,Fin.sum_univ_three,Matrix.trace] <;> norm_num <;> ring

theorem instrument_different :
    instrument 0 (Matrix.single 2 2 (1:ℂ)) 0 0 = (1/4:ℂ) := by
  norm_num [instrument_apply,diagonalSigns,weight,Matrix.single_apply,Fin.sum_univ_three]

end CornerWitness
