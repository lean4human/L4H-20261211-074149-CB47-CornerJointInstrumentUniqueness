import Target
import CornerWitness

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open CornerWitness

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have H := h 3 (by decide) (1 : Matrix.unitaryGroup (Fin 3) ℂ) false instrument
  simp only [show (↑(1 : Matrix.unitaryGroup (Fin 3) ℂ) : Mat) = 1 from rfl,
    Matrix.conjTranspose_one,one_mul,mul_one, Bool.false_eq_true,false_implies,and_true] at H
  have hJoin : (∀ x, (choi (instrument x)).PosSemidef) ∧
      (∀ X : Mat, (∑ x : I, instrument x X) =
        (1/(3^2-1):ℂ) • ((3 * Matrix.trace X) • (1:Mat) - X)) ∧
      (∀ (x : I) (X : Mat), Matrix.trace (instrument x X) =
        Matrix.trace (X * ((1/(3-1):ℂ) • ((1:Mat) - Matrix.single x x (1:ℂ))))) :=
    ⟨choi_instrument_positive,instrument_total,instrument_meter⟩
  have H0 := congrArg (fun M : Mat => M 0 0) ((H.mp hJoin) 0 (Matrix.single 2 2 (1:ℂ)))
  rw [instrument_different] at H0
  norm_num [Matrix.single_apply,Matrix.one_apply,Matrix.mul_apply,
    Matrix.trace,Fin.sum_univ_three,Matrix.sub_apply] at H0
