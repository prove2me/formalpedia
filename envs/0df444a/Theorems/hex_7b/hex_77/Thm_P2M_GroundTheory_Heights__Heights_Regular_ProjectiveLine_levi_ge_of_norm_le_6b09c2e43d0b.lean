-- Prove2me | Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_levi_ge_of_norm_le_6b09c2e43d0b
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_levi_ge_of_norm_le_6b09c2e43d0b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:40.743051+00:00
-- url     : https://prove2.me/theorems/7b7784a3-aafe-5d1f-bbd4-858746715b24
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line levi ge of norm le 6b09c2e43d0b: P2 M Ground Theory Heights  Heights Regular Projective Line levi ge of norm le 6b09c2e43d0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line levi ge of norm le 6b09c2e43d0b construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line levi ge of norm le 6b09c2e43d0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L427-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L427-L448

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_levi_ge_of_norm_le_6b09c2e43d0b {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (y w : Fin D → ℂ) (M : ℝ)
    (h : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M) : -M * ‖w‖ ^ 2 ≤ levi φ y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«levi_ge_of_norm_le» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_levi_ge_of_norm_le_6b09c2e43d0b
