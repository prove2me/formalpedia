-- Prove2me | Theorems.hex_ac.hex_49.Thm_GaussRepeaterNoGo_gaussian_channel_reference_characteristic
-- name    : GaussRepeaterNoGo.gaussian_channel_reference_characteristic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:38:09.404484+00:00
-- url     : https://prove2.me/theorems/ac49d20f-5a8a-5b68-a865-2fb1b074952a
-- title:
--   The Weyl law of a Gaussian channel holds on joint Fock states with a reference
-- statement:
--   The characteristic function of an arbitrary bipartite Fock density evolves under a Gaussian channel on the first block by transforming the first block of its Weyl argument and multiplying by the Gaussian channel factor. The reference Weyl argument is untouched.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof with a bipartite probe

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open Matrix
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo

theorem gaussian_channel_reference_characteristic {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    (L : Matrix (J × Fin 2) (I × Fin 2) ℝ) (B : Matrix (J × Fin 2) (J × Fin 2) ℝ)
    (d : J × Fin 2 → ℝ) (T : OscillatorKernel I → OscillatorKernel J)
    (hT : IsGaussianChannel L B d T) (ρ : State (Occupation I × Occupation A))
    (ξ : J × Fin 2 → ℝ) (η : A × Fin 2 → ℝ) :
    let eI := Equiv.sumArrowEquivProdArrow I A ℕ
    let eJ := Equiv.sumArrowEquivProdArrow J A ℕ
    oscillatorCharacteristic ((tensorApply T ρ.coefficients).submatrix eJ eJ)
        (fun p => Sum.elim (fun j => ξ (j,p.2)) (fun a => η (a,p.2)) p.1) =
      oscillatorCharacteristic (ρ.coefficients.submatrix eI eI)
        (fun p => Sum.elim (fun i => (L.transpose *ᵥ ξ) (i,p.2)) (fun a => η (a,p.2)) p.1) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ B.mulVec ξ : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
