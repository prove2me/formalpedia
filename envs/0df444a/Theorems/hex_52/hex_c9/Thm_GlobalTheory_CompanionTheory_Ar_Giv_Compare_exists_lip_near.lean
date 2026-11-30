-- Prove2me | Theorems.hex_52.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_exists_lip_near
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Compare.exists_lip_near
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:02.43454+00:00
-- url     : https://prove2.me/theorems/52c92025-f307-51a7-88d0-6e7eec6228ba
-- title:
--   Compare: exists lip near
-- statement:
--   The Compare construction uses the exists lip near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L14-L29

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_75.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GluedLocalRegularizationsOnAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Compare
open ReciprocityTheory.AnForm.P.RegularChartScaling

theorem GlobalTheory.CompanionTheory.Ar.Giv.Compare.exists_lip_near {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω Z : Set E} {F : E → G} (hΩ : IsOpen Ω)
    (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω) (hF : ContDiffOn ℝ 1 F Ω) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ z ∈ Z, ∀ w ∈ closedBall z r,
      w ∈ Ω ∧ ‖F w - F z‖ ≤ L * ‖w - z‖ := by sorry
