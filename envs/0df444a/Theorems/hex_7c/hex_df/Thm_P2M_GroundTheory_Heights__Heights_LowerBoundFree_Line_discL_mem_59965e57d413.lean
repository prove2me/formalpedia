-- Prove2me | Theorems.hex_7c.hex_df.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:47.078958+00:00
-- url     : https://prove2.me/theorems/7cdf6d50-fd43-5ed2-86e0-c9437d7fae87
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line disc L mem 59965e57d413: P2 M Ground Theory Heights  Heights Lower Bound Free Line disc L mem 59965e57d413
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line disc L mem 59965e57d413 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line disc L mem 59965e57d413 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ChartVel.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ChartVel.lean#L28-L29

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413 (s : ℂ) : discL s ∈ mcPts (mCoordIdeal yLine) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«discL_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_discL_mem_59965e57d413
