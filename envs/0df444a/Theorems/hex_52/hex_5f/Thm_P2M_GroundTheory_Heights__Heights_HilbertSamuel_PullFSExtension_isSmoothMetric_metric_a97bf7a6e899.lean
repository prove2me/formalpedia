-- Prove2me | Theorems.hex_52.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:46.998508+00:00
-- url     : https://prove2.me/theorems/525fed25-3db5-5a46-90b7-bfa9e3267548
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension is Smooth Metric metric a97bf7a6e899: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension is Smooth Metric metric a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension is Smooth Metric metric a97bf7a6e899 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension is Smooth Metric metric a97bf7a6e899 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L142-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L142-L151

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899 (e : Fin (D + 1) → Ix κ) {δ : ℝ} (hδ : 0 < δ) :
    IsSmoothMetric (metric e δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«isSmoothMetric_metric» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_isSmoothMetric_metric_a97bf7a6e899
