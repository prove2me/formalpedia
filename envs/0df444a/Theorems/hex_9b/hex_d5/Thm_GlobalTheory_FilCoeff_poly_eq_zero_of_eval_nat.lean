-- Prove2me | Theorems.hex_9b.hex_d5.Thm_GlobalTheory_FilCoeff_poly_eq_zero_of_eval_nat
-- name    : GlobalTheory.FilCoeff.poly_eq_zero_of_eval_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:04:42.207894+00:00
-- url     : https://prove2.me/theorems/9bd568b6-4f0c-40cb-93f4-76e0b6afccdd
-- title:
--   Fil Coeff: poly eq zero of eval nat
-- statement:
--   The Fil Coeff construction uses the poly eq zero of eval nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean#L7-L17

import Mathlib
import Definitions.hex_60.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfEvalNatCastAdd
import Definitions.hex_11.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.FilCoeff

theorem GlobalTheory.FilCoeff.poly_eq_zero_of_eval_nat {R : Type} [CommRing R]
    (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) :
    ∀ (n : ℕ) (F : R[X]), F.natDegree ≤ n → ∀ m : ℕ,
      (∀ k : ℕ, F.eval ((m + k : ℕ) : R) = 0) → F = 0 := by sorry
