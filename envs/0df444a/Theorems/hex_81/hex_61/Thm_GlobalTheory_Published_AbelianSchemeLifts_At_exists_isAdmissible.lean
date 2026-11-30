-- Prove2me | Theorems.hex_81.hex_61.Thm_GlobalTheory_Published_AbelianSchemeLifts_At_exists_isAdmissible
-- name    : GlobalTheory.Published.AbelianSchemeLifts.At.exists_isAdmissible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:05:31.451003+00:00
-- url     : https://prove2.me/theorems/81617889-2bec-556a-ab3c-8973b6354e51
-- title:
--   At: exists is Admissible
-- statement:
--   The At construction uses the exists is Admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsNoetherianRingDualNumber.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsNoetherianRingDualNumber.lean#L40-L45

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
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
open GlobalTheory GlobalTheory.Published
open GlobalTheory.SqLift
open GlobalTheory.Published.AbelianSchemeLifts GlobalTheory.Published.AbelianSchemeLifts.At
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {hI : I ^ 2 = 0} {π : R →+* R₀} {g : ℕ}
  {A₀ : Over (Sp R₀)} [GrpObj A₀] {A' : Over (Sp R)} [GrpObj A'] {i' : A₀.left ⟶ A'.left}

theorem GlobalTheory.Published.AbelianSchemeLifts.At.exists_isAdmissible (H : At hI π) (h' : IsGrpPullback A₀ A' (spMap π) i') (hA : IsAbelianScheme A')
    (hg : SmoothOfRelativeDimension g A'.hom) {X : Over (Sp R)} {i : A₀.left ⟶ X.left}
    (h : IsPullback i A₀.hom X.hom (spMap π)) (hX : Smooth X.hom) :
    ∃ F : Submodule R (HdR A'), GrothendieckMessing.IsAdmissible h' F ∧
      schemeFil (divided₂ hI) A₀ X i h.w = F.comap (crysToDR (divided₂ hI) h') := by sorry
