-- Prove2me | Theorems.hex_c3.hex_52.Thm_GlobalTheory_PolDeg_SymCoc_exists_genPtMap
-- name    : GlobalTheory.PolDeg.SymCoc.exists_genPtMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:09:13.681788+00:00
-- url     : https://prove2.me/theorems/c352d9b6-e340-5e96-b07e-74db2fdd0267
-- title:
--   Sym Coc: exists gen Pt Map
-- statement:
--   The Sym Coc construction uses the exists gen Pt Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedPeriodComparisonSymmCocycle.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedPeriodComparisonSymmCocycle.lean#L55-L65

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_5a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsPullDegId
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_75.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedPeriodComparisonSymmCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.SymCoc

theorem GlobalTheory.PolDeg.SymCoc.exists_genPtMap {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) : ∃ κ : (TK R').left ⟶ (TK R).left, κ ≫ jK R = jK R' ≫ spMap ρ := by sorry
