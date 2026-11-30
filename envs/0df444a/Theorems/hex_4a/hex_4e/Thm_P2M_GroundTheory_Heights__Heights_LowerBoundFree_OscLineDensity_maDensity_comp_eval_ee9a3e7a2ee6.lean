-- Prove2me | Theorems.hex_4a.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_maDensity_comp_eval_ee9a3e7a2ee6
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_maDensity_comp_eval_ee9a3e7a2ee6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:02.381601+00:00
-- url     : https://prove2.me/theorems/4a4e6477-6bd3-5482-81e8-1c1e31b3ed12
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density ma Density comp eval ee9a3e7a2ee6: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density ma Density comp eval ee9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density ma Density comp eval ee9a3e7a2ee6 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density ma Density comp eval ee9a3e7a2ee6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L15-L32

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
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
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_maDensity_comp_eval_ee9a3e7a2ee6 (u : ℂ → ℝ) (y : Fin 1 → ℂ) :
    maDensity (fun _ y' => u (y' 0)) y = Δ u (y 0) / (2 * Real.pi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLineDensity».«maDensity_comp_eval» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_maDensity_comp_eval_ee9a3e7a2ee6
