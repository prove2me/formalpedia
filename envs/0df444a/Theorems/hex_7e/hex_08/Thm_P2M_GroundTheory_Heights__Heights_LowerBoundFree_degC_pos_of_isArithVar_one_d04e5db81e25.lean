-- Prove2me | Theorems.hex_7e.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:02.137076+00:00
-- url     : https://prove2.me/theorems/7e08690f-2925-5e8f-b617-de8e8342af54
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free deg C pos of is Arith Var one d04e5db81e25: P2 M Ground Theory Heights  Heights Lower Bound Free deg C pos of is Arith Var one d04e5db81e25
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free deg C pos of is Arith Var one d04e5db81e25 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free deg C pos of is Arith Var one d04e5db81e25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PZhangLowerX.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PZhangLowerX.lean#L10-L30

import Mathlib
import Definitions.hex_08.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsZhangLowerX
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.CurvePointsFinite

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {W : Ideal (MRing ι)} (hW : IsArithVar W 1) : 0 < degC W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«degC_pos_of_isArithVar_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_degC_pos_of_isArithVar_one_d04e5db81e25
