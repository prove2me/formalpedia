-- Prove2me | Theorems.hex_7c.hex_1b.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_exists_iff
-- name    : GlobalTheory.Published.GrothendieckMessing.LiftHom.exists_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:48:34.001082+00:00
-- url     : https://prove2.me/theorems/7c1bb793-c431-5c9e-b4bf-b784d5a69a4b
-- title:
--   Lift Hom: exists iff
-- statement:
--   The Lift Hom construction uses the exists iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CanonicalOfAbelianDeRham.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CanonicalOfAbelianDeRham.lean#L77-L84

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}

theorem GlobalTheory.Published.GrothendieckMessing.LiftHom.exists_iff (H : LiftHom κ π) (h : IsGrpPullback A₀ A (spMap π) i)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (k : IsGrpPullback B₀ B (spMap π) j) (hB : IsAbelianScheme B)
    (hg' : SmoothOfRelativeDimension g' B.hom) (f₀ : A₀ ⟶ B₀) [IsMonHom f₀] :
    (∃ f : A ⟶ B, IsMonHom f ∧ i ≫ f.left = f₀.left ≫ j) ↔
      ∀ d ∈ liftFil κ h, push κ (spMap π) f₀ d ∈ liftFil κ k := by sorry
