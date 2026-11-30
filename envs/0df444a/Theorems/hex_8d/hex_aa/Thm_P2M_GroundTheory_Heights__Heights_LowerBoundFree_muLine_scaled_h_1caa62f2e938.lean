-- Prove2me | Theorems.hex_8d.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_muLine_scaled_h_1caa62f2e938
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_muLine_scaled_h_1caa62f2e938
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:42.446763+00:00
-- url     : https://prove2.me/theorems/8daa093d-c4fe-5ee1-a84f-7aed256b136c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free mu Line scaled h 1caa62f2e938: P2 M Ground Theory Heights  Heights Lower Bound Free mu Line scaled h 1caa62f2e938
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free mu Line scaled h 1caa62f2e938 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free mu Line scaled h 1caa62f2e938 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample.lean#L64-L80

import Mathlib
import Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_b7.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitDegree
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_d2.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_muLine_scaled_h_1caa62f2e938 (hMu : MuMetricLine.Statement) (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
    (c : ℝ) (hc : 0 < c) (z : (Σ _ : Unit, Fin 2) → ℂ) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    (muLine (lineHodgeScaled II hII c hc)).h z = Real.sqrt c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«muLine_scaled_h» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_muLine_scaled_h_1caa62f2e938
