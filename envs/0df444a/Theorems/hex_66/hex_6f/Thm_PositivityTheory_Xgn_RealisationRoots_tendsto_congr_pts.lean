-- Prove2me | Theorems.hex_66.hex_6f.Thm_PositivityTheory_Xgn_RealisationRoots_tendsto_congr_pts
-- name    : PositivityTheory.Xgn.RealisationRoots.tendsto_congr_pts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:57:34.921954+00:00
-- url     : https://prove2.me/theorems/666ffc2e-4af5-5e35-8efa-452b3637cab4
-- title:
--   Realisation Roots: tendsto congr pts
-- statement:
--   The Realisation Roots construction uses the tendsto congr pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L167-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L167-L176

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

theorem PositivityTheory.Xgn.RealisationRoots.tendsto_congr_pts (P : Ideal (MRing ι)) {e : ℕ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (φ : ℝ → Fin e → ((Σ k, ι k) → ℂ) → ℝ) {g g' : ℝ → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ t, 0 < t → t ≤ t₀ → ∀ z ∈ mcPts P, g t z = -g' t z)
    (h' : Tendsto (fun t => ptsIntegral P (φ t) (g' t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ptsIntegral P (φ t) (g t)) (𝓝[>] 0) (𝓝 0) := by sorry
