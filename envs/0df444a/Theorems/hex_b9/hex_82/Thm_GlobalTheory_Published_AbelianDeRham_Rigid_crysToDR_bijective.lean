-- Prove2me | Theorems.hex_b9.hex_82.Thm_GlobalTheory_Published_AbelianDeRham_Rigid_crysToDR_bijective
-- name    : GlobalTheory.Published.AbelianDeRham.Rigid.crysToDR_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:09.779385+00:00
-- url     : https://prove2.me/theorems/b98207a0-9113-5ee7-a923-2371b8513406
-- title:
--   Rigid: crys To DR bijective
-- statement:
--   The Rigid construction uses the crys To DR bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CrysToDRBijective.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CrysToDRBijective.lean#L81-L86

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AbelianDeRham
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {g : ℕ}

theorem GlobalTheory.Published.AbelianDeRham.Rigid.crysToDR_bijective (H : Rigid) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {I : Ideal R} {κ : DividedPowers I} (hκ : IsNilDP κ)
    {R₀ : Type} [CommRing R₀] {π : R →+* R₀} (hπ : Function.Surjective π) (hI : RingHom.ker π = I)
    {A₀ : Over (Sp R₀)} [GrpObj A₀] {i : A₀.left ⟶ A.left} (h : IsGrpPullback A₀ A (spMap π) i) :
    Function.Bijective (crysToDR κ h) := by sorry
