-- Prove2me | Theorems.hex_49.hex_be.Thm_GlobalTheory_LiftSys_rhoBC_of_abelianLift
-- name    : GlobalTheory.LiftSys.rhoBC_of_abelianLift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:45:17.785163+00:00
-- url     : https://prove2.me/theorems/49be68f0-2c0c-5c32-ae40-1ecee513f496
-- title:
--   Lift Sys: rho BC of abelian Lift
-- statement:
--   The Lift Sys construction uses the rho BC of abelian Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeCrystalReducesToDeRhamSqZero.lean#L42-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeCrystalReducesToDeRhamSqZero.lean#L42-L80

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_7e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairRestrictionInjectiveFirstCohomology
import Definitions.hex_a9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeCrystalReducesToDeRhamSqZero
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftSys

theorem GlobalTheory.LiftSys.rhoBC_of_abelianLift : CrystallineSmoothLift → AbelianHodgeDeRham → ∀ (R R₀ : Type) [CommRing R] [CommRing R₀]
    (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (g : ℕ)
    (A₀ : Over (Sp R₀)) [GrpObj A₀] (A' : Over (Sp R)) [GrpObj A'] (i' : A₀.left ⟶ A'.left)
    (h' : IsGrpPullback A₀ A' (spMap π) i'), IsAbelianScheme A' → SmoothOfRelativeDimension g A'.hom →
    RhoBC hI hk A₀.hom := by sorry
