-- Prove2me | Theorems.hex_8f.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Compare_overlap_pair
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.Compare.overlap_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:38:05.151446+00:00
-- url     : https://prove2.me/theorems/8f4e103f-3772-5e10-be34-30b4568b2a74
-- title:
--   Compare: overlap pair
-- statement:
--   The Compare construction uses the overlap pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L38-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GluedLocalRegularizationsOnAtlas.lean#L38-L82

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.Compare.overlap_pair {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] (B : FinHolAtlas e X)
    (j k : Fin B.n) (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target) (g : X → ℝ)
    (hg : ContDiffOn ℝ 1 (g ∘ (B.chart j).symm)
      ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (B.chart k).source)) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4),
      ∀ w ∈ closedBall (B.chart j y) r, w ∈ (B.chart j).target ∧
        (B.chart j).symm w ∈ (B.chart k).source ∧
        ‖B.chart k ((B.chart j).symm w) - B.chart k y‖ ≤ L * ‖w - B.chart j y‖ ∧
        |g ((B.chart j).symm w) - g y| ≤ L * ‖w - B.chart j y‖ := by sorry
