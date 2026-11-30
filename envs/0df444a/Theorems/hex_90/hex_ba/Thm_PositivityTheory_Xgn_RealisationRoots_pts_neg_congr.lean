-- Prove2me | Theorems.hex_90.hex_ba.Thm_PositivityTheory_Xgn_RealisationRoots_pts_neg_congr
-- name    : PositivityTheory.Xgn.RealisationRoots.pts_neg_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:00:08.543704+00:00
-- url     : https://prove2.me/theorems/90ba139d-94f6-4dcf-aca4-e4650cf8c1b4
-- title:
--   Realisation Roots: pts neg congr
-- statement:
--   The Realisation Roots construction uses the pts neg congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L19-L32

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

theorem PositivityTheory.Xgn.RealisationRoots.pts_neg_congr (P : Ideal (MRing ι)) {e : ℕ}
    (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) {g g' : ((Σ k, ι k) → ℂ) → ℝ} (h : ∀ z ∈ mcPts P, g z = -g' z) :
    ptsIntegral P φ g = -ptsIntegral P φ g' := by sorry
