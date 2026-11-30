-- Prove2me | Theorems.hex_62.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Giv_mollify_converges_C2_rate
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.mollify_converges_C2_rate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:21.092296+00:00
-- url     : https://prove2.me/theorems/623979e5-2ba6-4d74-83fd-014edee26ffd
-- title:
--   Giv: mollify converges C2 rate
-- statement:
--   The Giv construction uses the mollify converges C2 rate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MollifyConvergesC2Rate.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MollifyConvergesC2Rate.lean#L10-L60

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_51.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MollifyConvergesC2Rate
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

theorem GlobalTheory.CompanionTheory.Ar.Giv.mollify_converges_C2_rate :
    ∀ (D : ℕ) (ρ : ReciprocityTheory.AnForm.A.Mollifier D) (V K : Set (Fin D → ℂ)) (u : (Fin D → ℂ) → ℝ) (w : ℝ → (Fin D → ℂ) → ℝ), IsOpen V → IsCompact K → K ⊆ V → ContDiffOn ℝ ∞ u V → (∀ᶠ t in 𝓝[>] (0 : ℝ), Set.EqOn (w t) u V) → TendstoUniformlyOn (fun t => ReciprocityTheory.AnForm.A.molli ρ t (w t)) (u) (𝓝[>] 0) K ∧ TendstoUniformlyOn (fun t => fderiv ℝ (ReciprocityTheory.AnForm.A.molli ρ t (w t))) (fderiv ℝ (u)) (𝓝[>] 0) K ∧ TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (ReciprocityTheory.AnForm.A.molli ρ t (w t)))) (fderiv ℝ (fderiv ℝ (u))) (𝓝[>] 0) K ∧ ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ K, ‖fderiv ℝ (ReciprocityTheory.AnForm.A.molli ρ t (w t)) z - fderiv ℝ (u) z‖ ≤ M * t := by sorry
