-- Prove2me | Theorems.hex_4b.hex_96.Thm_GlobalTheory_SqLift_schemeFil_eq_liftFil
-- name    : GlobalTheory.SqLift.schemeFil_eq_liftFil
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:58.4693+00:00
-- url     : https://prove2.me/theorems/4b96c171-633f-57a2-ae42-8ddf2c9e7926
-- title:
--   Sq Lift: scheme Fil eq lift Fil
-- statement:
--   The Sq Lift construction uses the scheme Fil eq lift Fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimitiveCrystalHodgeLiftClasses.lean#L26-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimitiveCrystalHodgeLiftClasses.lean#L26-L57

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SqLift
variable {R : Type} [CommRing R] {I : Ideal R}

theorem GlobalTheory.SqLift.schemeFil_eq_liftFil (κ : DividedPowers I) {S : Scheme.{0}} {t : S ⟶ Sp R} {A₀ : Over S} [GrpObj A₀]
    {A : Over (Sp R)} [GrpObj A] {i : A₀.left ⟶ A.left} (h : IsGrpPullback A₀ A t i) (hp : AllPrim (dp0 R) (𝟙 _) A) :
    schemeFil κ A₀ A i h.1.w = liftFil κ h := by sorry
