-- Prove2me | Theorems.hex_ad.hex_39.Thm_GroundTheory_FunctionField_Place_valuation_le_exp_iff
-- name    : GroundTheory.FunctionField.Place.valuation_le_exp_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:26:35.728225+00:00
-- url     : https://prove2.me/theorems/ad39b91d-6ba2-54f7-8dc4-5b420203bdd7
-- title:
--   Place: valuation le exp iff
-- statement:
--   The Place construction uses the valuation le exp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean#L12-L15

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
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
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.valuation_le_exp_iff (v : Place k K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    v.valuation x ≤ WithZero.exp n ↔ -n ≤ v.ord x := by sorry
