-- Prove2me | Theorems.hex_ca.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_N_06b279af22d3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_N_06b279af22d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:59.09537+00:00
-- url     : https://prove2.me/theorems/ca91bb91-4771-4892-9478-5545879b6f2f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled N 06b279af22d3: P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled N 06b279af22d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled N 06b279af22d3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled N 06b279af22d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L82-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L82-L83

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_N_06b279af22d3 (II : IntersectionSystem) (hII) (c : ℝ) (hc : 0 < c) :
    (lineDataScaled II hII c hc).N = 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«lineDataScaled_N» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_N_06b279af22d3
