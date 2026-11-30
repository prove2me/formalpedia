-- Prove2me | Theorems.hex_d3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_sChart_projL_discL_e3af6e76ff75
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_sChart_projL_discL_e3af6e76ff75
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:28:05.395835+00:00
-- url     : https://prove2.me/theorems/d396b6a3-bf5a-5f4b-bd56-cfe5b2f7a86a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line s Chart proj L disc L e3af6e76ff75: P2 M Ground Theory Heights  Heights Lower Bound Free Line s Chart proj L disc L e3af6e76ff75
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line s Chart proj L disc L e3af6e76ff75 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line s Chart proj L disc L e3af6e76ff75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ChartVel.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ChartVel.lean#L31-L37

import Mathlib
import Definitions.hex_d0.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StNbarChartSemipos
import Definitions.hex_a2.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ChartVel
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_sChart_projL_discL_e3af6e76ff75 (s : ℂ) : sChart 0 (projL (discL s)) = fun _ => (2 : ℂ)⁻¹ * s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«sChart_projL_discL» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_sChart_projL_discL_e3af6e76ff75
