-- Prove2me | Theorems.hex_d6.hex_bf.Thm_GlobalTheory_UChart_sepAt_rescale
-- name    : GlobalTheory.UChart.sepAt_rescale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:55:55.340942+00:00
-- url     : https://prove2.me/theorems/d6bf60fd-0cbd-59fe-9c61-7a9abffa6bcb
-- title:
--   UChart: sep At rescale
-- statement:
--   The UChart construction uses the sep At rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMonoFamNontrivial.lean#L329-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsMonoFamNontrivial.lean#L329-L362

import Mathlib
import Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOverIff
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsConstAlongConeZero
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_6a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPartOfPeriodTauMonomial
import Definitions.hex_83.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosCombinationSmoothConeSymmIntForm
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeAtInteriorPoint
import Definitions.hex_1a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianPolarized
import Definitions.hex_49.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformizationAbelian
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_3c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcWitnessModelPoint
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_1f.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFan
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {φ : InvFun (𝓞 E)}
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
open GlobalTheory.RigChart GlobalTheory.RigChart.Model GlobalTheory.ToricData ReciprocityTheory.ChartRestriction.G.Out.InhTate
variable {V : Type} [CommRing V] [IsDomain V] {m : ℕ} {K : Type} [Field K]

theorem GlobalTheory.UChart.sepAt_rescale (Q : DegPre V) (s : Fin m → V) (gam : Fin m → LinearMap.BilinForm ℤ Q.X) (ev : V →+* K)
    (k₀ : Subfield K) (u : Fin m → Vˣ) (h : SepAt Q s gam ev k₀) : SepAt Q (fun i => u i * s i) gam ev k₀ := by sorry
