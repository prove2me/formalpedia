-- Prove2me | Theorems.hex_b3.hex_66.Thm_GroundTheory_FunctionField_Place_valuation_aeval_sub_coeff_zero_le
-- name    : GroundTheory.FunctionField.Place.valuation_aeval_sub_coeff_zero_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:01.294506+00:00
-- url     : https://prove2.me/theorems/b366b698-5f43-48fb-9de7-013f6792de89
-- title:
--   Place: valuation aeval sub coeff zero le
-- statement:
--   The Place construction uses the valuation aeval sub coeff zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L59-L66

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

theorem GroundTheory.FunctionField.Place.valuation_aeval_sub_coeff_zero_le (v : Place k K) {x : K} (hx : v.valuation x ≤ 1)
    (p : k[X]) : v.valuation (aeval x p - algebraMap k K (p.coeff 0)) ≤ v.valuation x := by sorry
