-- Prove2me | Theorems.hex_c8.hex_70.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:27:58.810215+00:00
-- url     : https://prove2.me/theorems/c870aa70-b7a4-443d-b505-2e2dc89f0cb4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg pivot indep 1a68c8fa3328: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg pivot indep 1a68c8fa3328
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg pivot indep 1a68c8fa3328 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg pivot indep 1a68c8fa3328 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L156-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L156-L164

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328 (F : Type) [Field F] (Ψ : Type) (n : ℕ) :
    AlgebraicIndependent F (fun q : PivotIdxLe Ψ n => pivotMinor (genMatFr F Ψ n q.1) q.2.1 q.2.2.1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«pivot_indep» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_pivot_indep_1a68c8fa3328
