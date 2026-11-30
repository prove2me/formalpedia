-- Prove2me | Theorems.hex_6a.hex_a6.Thm_GlobalTheory_Published_AbelianSchemeLifts_At_exists_iso
-- name    : GlobalTheory.Published.AbelianSchemeLifts.At.exists_iso
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:56:32.620127+00:00
-- url     : https://prove2.me/theorems/6aa6c1d1-e237-5702-9443-0901ed620767
-- title:
--   At: exists iso
-- statement:
--   The At construction uses the exists iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsNoetherianRingDualNumber.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsNoetherianRingDualNumber.lean#L54-L59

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

theorem GlobalTheory.Published.AbelianSchemeLifts.At.exists_iso (H : At hI π) (h' : IsGrpPullback A₀ A' (spMap π) i') (hA : IsAbelianScheme A')
    (hg : SmoothOfRelativeDimension g A'.hom) {X Y : Over (Sp R)} {i : A₀.left ⟶ X.left} {j : A₀.left ⟶ Y.left}
    (h : IsPullback i A₀.hom X.hom (spMap π)) (k : IsPullback j A₀.hom Y.hom (spMap π)) (hX : Smooth X.hom)
    (hY : Smooth Y.hom) (e : schemeFil (divided₂ hI) A₀ X i h.w = schemeFil (divided₂ hI) A₀ Y j k.w) :
    ∃ e : X ≅ Y, i ≫ e.hom.left = j := by sorry
