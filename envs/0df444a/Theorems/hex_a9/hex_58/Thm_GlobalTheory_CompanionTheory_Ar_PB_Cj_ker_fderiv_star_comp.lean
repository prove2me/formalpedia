-- Prove2me | Theorems.hex_a9.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_ker_fderiv_star_comp
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Cj.ker_fderiv_star_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:17:00.606447+00:00
-- url     : https://prove2.me/theorems/a958b035-fc30-5141-8847-644e94071e4d
-- title:
--   Cj: ker fderiv star comp
-- statement:
--   The Cj construction uses the ker fderiv star comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationAntiholomorphicCharts.lean#L50-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationAntiholomorphicCharts.lean#L50-L60

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOfImmersionCompositionStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.Cj.ker_fderiv_star_comp {e : ℕ} {ψ : (Fin e → ℂ) → (Σ k, ι k) → ℂ} {w : Fin e → ℂ}
    (h : DifferentiableAt ℂ ψ w) (hk : (fderiv ℂ ψ w).ker = ⊥) :
    (fderiv ℂ (star ∘ ψ ∘ star) (star w)).ker = ⊥ := by sorry
