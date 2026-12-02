-- Prove2me | Theorems.hex_74.hex_e5.Thm_PositivityTheory_Xgn_RealisationRoots_add_update
-- name    : PositivityTheory.Xgn.RealisationRoots.add_update
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:50:28.132283+00:00
-- url     : https://prove2.me/theorems/74e565ca-77a6-5798-8810-81c55d1b2452
-- title:
--   Realisation Roots: add update
-- statement:
--   The Realisation Roots construction uses the add update property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L55-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/RootOfRealisationTelescoping.lean#L55-L97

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

theorem PositivityTheory.Xgn.RealisationRoots.add_update (hE : ResExistsStatement) {e : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P (e + 1))
    {L : Fin e → HermLine ι} (hL : ∀ j, IsSmoothHerm (L j)) (j : Fin e) {A B C G : HermLine ι}
    (hA : IsSmoothHerm A) (hB : IsSmoothHerm B) (hC : IsSmoothHerm C) (hG : IsSmoothHerm G) (h0 : G.a = 0)
    (h : ∀ z ∈ mcPts P, A.h z * B.h z = C.h z) :
    ptsIntegral P (pot (Function.update L j C)) (fun z => Real.log (G.h z)) =
      ptsIntegral P (pot (Function.update L j A)) (fun z => Real.log (G.h z)) +
        ptsIntegral P (pot (Function.update L j B)) (fun z => Real.log (G.h z)) := by sorry
