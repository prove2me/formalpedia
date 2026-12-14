-- Prove2me | Theorems.hex_d5.hex_00.Thm_GaussRepeaterNoGo_homodyne_reference_gaussian_conditioning
-- name    : GaussRepeaterNoGo.homodyne_reference_gaussian_conditioning
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:24:01.411589+00:00
-- url     : https://prove2.me/theorems/d5005efc-5400-53bf-a185-7b9727350ef1
-- title:
--   Homodyne conditioning of a joint Gaussian state with a Fock reference
-- statement:
--   Homodyne detection on one mode of a joint Gaussian density satisfies the usual conditional Gaussian law with an untouched Fock reference. For almost every outcome the normalized joint branch is a density with the Schur-complement covariance, the conditional displacement, and the vacuum on the reset mode.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof, conditioned Gaussian operations on the squeezed probe

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClass IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo

theorem homodyne_reference_gaussian_conditioning {I A : Type}
    [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (j : I) (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I)
    (hH : IsHomodyneReset j H) (ρ : State (Occupation I × Occupation A))
    (V : Matrix ((I ⊕ A) × Fin 2) ((I ⊕ A) × Fin 2) ℝ) (hV : V.transpose = V)
    (d : (I ⊕ A) × Fin 2 → ℝ) (hv : 0 < V (Sum.inl j,0) (Sum.inl j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow I A ℕ) (Equiv.sumArrowEquivProdArrow I A ℕ)) ξ =
        Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x : Fin 1 → ℝ,
      let e := Equiv.sumArrowEquivProdArrow I A ℕ
      let k : (I ⊕ A) × Fin 2 := (Sum.inl j,0)
      let v := V k k
      let p := (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x 0 - d k)^2 / v)
      let M := (tensorApply (H x) ρ.coefficients).submatrix e e
      IsDensity (p⁻¹ • M) ∧
      ∀ ξ : (I ⊕ A) × Fin 2 → ℝ,
        let w := fun a : (I ⊕ A) × Fin 2 => if a.1 = Sum.inl j then 0 else ξ a
        let α := (V *ᵥ w) k
        oscillatorCharacteristic (p⁻¹ • M) ξ =
          Complex.exp (-(((w ⬝ᵥ (V *ᵥ w) + ξ (Sum.inl j,0)^2 + ξ (Sum.inl j,1)^2 - α^2 / v) : ℝ) : ℂ) / 4 +
            Complex.I * (((d ⬝ᵥ w + α * (x 0 - d k) / v) : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
