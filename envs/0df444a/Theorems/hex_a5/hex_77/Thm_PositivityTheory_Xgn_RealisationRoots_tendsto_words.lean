-- Prove2me | Theorems.hex_a5.hex_77.Thm_PositivityTheory_Xgn_RealisationRoots_tendsto_words
-- name    : PositivityTheory.Xgn.RealisationRoots.tendsto_words
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:35.335557+00:00
-- url     : https://prove2.me/theorems/a5777bf0-148f-518b-b3b0-65915a3e002c
-- title:
--   Realisation Roots: tendsto words
-- statement:
--   The Realisation Roots construction uses the tendsto words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L107-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L107-L165

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_4a.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_RootOfRealisationTelescoping
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RealisationRoots
open ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)}

theorem PositivityTheory.Xgn.RealisationRoots.tendsto_words (hE : ResExistsStatement) {e : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P (e + 1))
    {σ ρ : Type} {t₀ : ℝ} (ht₀ : 0 < t₀) (ℓ : σ → ℝ → HermLine ι) (x : ℝ → ρ → HermLine ι) (G : ℝ → HermLine ι)
    (hℓ : ∀ a t, 0 < t → t ≤ t₀ → IsSmoothHerm (ℓ a t)) (hx : ∀ t r, IsSmoothHerm (x t r))
    (hG : ∀ t, IsSmoothHerm (G t)) (h0 : ∀ t, (G t).a = 0)
    (hrel : ∀ r, ∃ a, (∃ b, ∀ t, 0 < t → t ≤ t₀ → ∀ z ∈ mcPts P, (x t r).h z * (ℓ a t).h z = (ℓ b t).h z) ∨
      ∀ t, 0 < t → t ≤ t₀ → ∀ z ∈ mcPts P, (x t r).h z * (ℓ a t).h z = 1)
    (hw : ∀ w : Fin e → σ, Tendsto (fun t => ptsIntegral P (pot fun j => ℓ (w j) t)
      (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0))
    (s : Finset (Fin e)) : ∀ L : ℝ → Fin e → HermLine ι, (∀ j ∈ s, ∃ r, ∀ t, L t j = x t r) →
      (∀ j ∉ s, ∃ a, ∀ t, L t j = ℓ a t) →
      Tendsto (fun t => ptsIntegral P (pot (L t)) (fun z => Real.log ((G t).h z))) (𝓝[>] 0) (𝓝 0) := by sorry
