-- Prove2me | Theorems.hex_cd.hex_3d.Thm_P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
-- name    : P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:34:59.118008+00:00
-- url     : https://prove2.me/theorems/cd3d7ae9-de9b-4620-9cdb-d06e4f4104b3
-- title:
--   P2 M Ground Theory Function Field Place valuation aeval le one  e9c953212819: P2 M Ground Theory Function Field Place valuation aeval le one  e9c953212819
-- statement:
--   The P2 M Ground Theory Function Field Place valuation aeval le one  e9c953212819 construction uses the P2 M Ground Theory Function Field Place valuation aeval le one  e9c953212819 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L54-L57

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

theorem P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819 (v : Place k K) {x : K} (hx : v.valuation x ≤ 1) (p : k[X]) :
    v.valuation (aeval x p) ≤ 1 := by sorry

alias «GroundTheory».«FunctionField».«Place».«valuation_aeval_le_one'» := P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
