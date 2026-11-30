-- Prove2me | Theorems.hex_ad.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:28:32.337195+00:00
-- url     : https://prove2.me/theorems/ad5aa530-811c-52dd-a431-905a33c11229
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg ratio indep 4448d2e91bb4: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg ratio indep 4448d2e91bb4
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg ratio indep 4448d2e91bb4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Ratio Trdeg ratio indep 4448d2e91bb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L24-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagRatioTrdeg.lean#L24-L81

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4 (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] [DecidableEq ι] {y : ι → E}
    (hy : AlgebraicIndependent F y) (δ : ι → ι) (hδ : ∀ i, δ (δ i) = δ i) :
    AlgebraicIndependent F (fun i => if δ i = i then y i else y i / y (δ i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagRatioTrdeg».«ratio_indep» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_ratio_indep_4448d2e91bb4
