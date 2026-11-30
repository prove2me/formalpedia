-- Prove2me | Theorems.hex_4c.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GlueC2_glue_C2_local
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_C2_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:27.577991+00:00
-- url     : https://prove2.me/theorems/4c910213-30af-5fc0-984f-d8343bb93eab
-- title:
--   Glue C2: glue C2 local
-- statement:
--   The Glue C2 construction uses the glue C2 local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueC2Explicit.lean#L557-L690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizationGlueC2Explicit.lean#L557-L690

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.glue_C2_local [T2Space X] (A B : FinHolAtlas e X) [Nonempty (Fin B.n)] (s : X → X → ℂ)
    (ph : X → ℝ) (hAB : A.Compatible B) (hcov : ∀ x, ∃ j, x ∈ chartBall B j 1)
    (h2 : ∀ j, closedBall (0 : Fin e → ℂ) 2 ⊆ (B.chart j).target)
    (hbd : IsClosed (bdry s)) (hph : A.SmoothOn (bdry s)ᶜ ph) (η : Fin B.n → X → ℝ)
    (hη : ∀ j, A.Smooth (η j) ∧ (∀ y, -1 ≤ η j y ∧ η j y ≤ 0) ∧
      (∀ y ∈ chartBall B j 1, η j y = 0) ∧ ∀ y ∉ chartBall B j (9 / 8), η j y = -1)
    (K₀ t₀ : ℝ) (δ Mb : ℝ → ℝ) (f : ℝ → Fin B.n → X → ℝ) (ht₀ : 0 < t₀)
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (H : ∀ t, 0 < t → t ≤ t₀ → t ≤ δ t ∧ δ t ≤ 1 ∧
      (∀ j, A.SmoothOn (chartBall B j (5 / 4)) (f t j)) ∧
      (∀ j, ∀ y ∈ chartBall B j (5 / 4), |f t j y| ≤ Mb t) ∧
      ∀ j k, ∀ y ∈ chartBall B j (5 / 4) ∩ chartBall B k (5 / 4), |f t j y - f t k y| ≤ δ t)
    (hc : ∀ j, ∀ K' ⊆ ball (0 : Fin e → ℂ) (5 / 4) ∩ (B.chart j).symm ⁻¹' (bdry s)ᶜ, IsCompact K' →
      TendstoUniformlyOn (fun t => f t j ∘ (B.chart j).symm) (ph ∘ (B.chart j).symm) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (f t j ∘ (B.chart j).symm))
        (fderiv ℝ (ph ∘ (B.chart j).symm)) (𝓝[>] 0) K' ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (f t j ∘ (B.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (ph ∘ (B.chart j).symm))) (𝓝[>] 0) K' ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ K',
        ‖fderiv ℝ (f t j ∘ (B.chart j).symm) z - fderiv ℝ (ph ∘ (B.chart j).symm) z‖ ≤ M * t)
    (jA : Fin A.n) (z₀ : Fin e → ℂ)
    (hz₀ : z₀ ∈ (A.chart jA).target ∩ (A.chart jA).symm ⁻¹' (bdry s)ᶜ) :
    ∃ N ∈ 𝓝 z₀, TendstoC2On (fun t => (fun y => ReciprocityTheory.AnForm.A.regMax (δ t)
        (fun j => glueArg B (f t) η (δ t) (Mb t) j y) + K₀ * δ t) ∘ (A.chart jA).symm)
      (ph ∘ (A.chart jA).symm) N := by sorry
