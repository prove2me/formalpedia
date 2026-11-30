-- Prove2me | Theorems.hex_98.hex_47.Thm_GlobalTheory_EvalNatCastZero_eq_zero_of_eval_natCast_add
-- name    : GlobalTheory.EvalNatCastZero.eq_zero_of_eval_natCast_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:58:14.84101+00:00
-- url     : https://prove2.me/theorems/98477b55-48c3-59e6-82d5-042cef263954
-- title:
--   Eval Nat Cast Zero: eq zero of eval nat Cast add
-- statement:
--   The Eval Nat Cast Zero construction uses the eq zero of eval nat Cast add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfEvalNatCastAdd.lean#L7-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfEvalNatCastAdd.lean#L7-L33

import Mathlib
import Definitions.hex_60.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfEvalNatCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EvalNatCastZero
open Polynomial

theorem GlobalTheory.EvalNatCastZero.eq_zero_of_eval_natCast_add {R : Type} [CommRing R]
    (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) (n : ℕ) (F : Polynomial R) (hF : F.natDegree ≤ n)
    (m : ℕ) (h : ∀ k : ℕ, Polynomial.eval ((m + k : ℕ) : R) F = 0) : F = 0 := by sorry
