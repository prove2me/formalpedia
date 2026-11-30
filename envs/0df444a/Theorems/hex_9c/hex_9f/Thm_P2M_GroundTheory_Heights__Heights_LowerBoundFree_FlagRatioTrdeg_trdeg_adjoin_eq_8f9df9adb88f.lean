-- Prove2me | Theorems.hex_9c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:20.365087+00:00
-- url     : https://prove2.me/theorems/9c9f9e78-3bf3-4170-b1af-f73056fa642f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg trdeg adjoin eq 8f9df9adb88f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg trdeg adjoin eq 8f9df9adb88f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg trdeg adjoin eq 8f9df9adb88f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg trdeg adjoin eq 8f9df9adb88f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L15-L22

import Mathlib
import Definitions.hex_ad.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagRatioTrdeg
import Definitions.hex_62.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotAlgIndep
import Definitions.hex_ca.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagPivotIdentity
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagRatioTrdeg

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f {F E ι : Type} [Field F] [Field E] [Algebra F E] {x : ι → E}
    (hx : AlgebraicIndependent F x) :
    Algebra.trdeg F (IntermediateField.adjoin F (Set.range x)) = Cardinal.mk ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«trdeg_adjoin_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_trdeg_adjoin_eq_8f9df9adb88f
