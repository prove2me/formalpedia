-- Prove2me | Theorems.hex_ca.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_heightMU_scaled_3db603a6e5fc
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_heightMU_scaled_3db603a6e5fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:19.524505+00:00
-- url     : https://prove2.me/theorems/cabf5338-ca96-5e2a-9810-8b5acc43ef11
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free height MU scaled 3db603a6e5fc: P2 M Ground Theory Heights  Heights Lower Bound Free height MU scaled 3db603a6e5fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free height MU scaled 3db603a6e5fc construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free height MU scaled 3db603a6e5fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample.lean#L84-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample.lean#L84-L124

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
import Theorems.hex_0b.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo Line
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_heightMU_scaled_3db603a6e5fc (hMu : MuMetricLine.Statement) (II : IntersectionSystem)
    (hII : IsIntersectionSystem II) (R : WeightReg (PBlk 2)) (eps t' : ℝ) {W : Ideal (MRing (PBlk 2))}
    (hW : IsArithVar W 1) (hH : IsMultiHomogIdeal W) (hdeg : 0 < degC W) (c : ℝ) (hc : 0 < c) :
    heightMU (lineDataScaled II (fsHeight_nonneg II hII) c hc)
        (lineHodgeScaled II (fsHeight_nonneg II hII) c hc) R eps t' W =
      heightMU (lineDataScaled II (fsHeight_nonneg II hII) 1 one_pos)
        (lineHodgeScaled II (fsHeight_nonneg II hII) 1 one_pos) R eps t' W + Real.log (Real.sqrt c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«heightMU_scaled» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_heightMU_scaled_3db603a6e5fc
