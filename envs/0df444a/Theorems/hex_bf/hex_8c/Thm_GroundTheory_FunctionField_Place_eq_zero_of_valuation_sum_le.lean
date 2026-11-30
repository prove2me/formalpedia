-- Prove2me | Theorems.hex_bf.hex_8c.Thm_GroundTheory_FunctionField_Place_eq_zero_of_valuation_sum_le
-- name    : GroundTheory.FunctionField.Place.eq_zero_of_valuation_sum_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:12:19.067628+00:00
-- url     : https://prove2.me/theorems/bf8ce85f-0eab-4fc4-8d7e-8b41abfbc328
-- title:
--   Place: eq zero of valuation sum le
-- statement:
--   The Place construction uses the eq zero of valuation sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L84-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L84-L135

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.eq_zero_of_valuation_sum_le (v : Place k K) {f : ℕ} {s : Fin f → K}
    (hs1 : ∀ α, v.valuation (s α) ≤ 1)
    (hs : ∀ d : Fin f → k, v.valuation (∑ α, algebraMap k K (d α) * s α) < 1 → d = 0)
    {π : K} (hπ0 : π ≠ 0) (hπ : v.valuation π < 1) :
    ∀ (e : ℕ) (d : Fin e → Fin f → k),
      v.valuation (∑ a, ∑ α, algebraMap k K (d a α) * (π ^ (a : ℕ) * s α)) ≤
        v.valuation π ^ e → d = 0 := by sorry
