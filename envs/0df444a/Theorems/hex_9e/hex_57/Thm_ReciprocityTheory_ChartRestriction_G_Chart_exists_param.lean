-- Prove2me | Theorems.hex_9e.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_param
-- name    : ReciprocityTheory.ChartRestriction.G.Chart.exists_param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:03:08.164712+00:00
-- url     : https://prove2.me/theorems/9e57678c-4566-5450-a8a8-cd91ec66d474
-- title:
--   Chart: exists param
-- statement:
--   The Chart construction uses the exists param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L142-L162

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]

theorem ReciprocityTheory.ChartRestriction.G.Chart.exists_param {B : Type} [CommRing B] [Algebra R B] [Algebra.Smooth R B] (e : B →ₐ[R] R) (p : Ideal R) [p.IsPrime] :
    ∃ f : B, e f ∉ p ∧ ∃ (n : ℕ) (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra (Localization.Away (e f)) S)
      (_ : IsScalarTower R (Localization.Away (e f)) S) (_ : Algebra (MvPolynomial (Fin n) (Localization.Away (e f))) S)
      (_ : IsScalarTower (Localization.Away (e f)) (MvPolynomial (Fin n) (Localization.Away (e f))) S)
      (_ : Algebra.FormallyEtale (MvPolynomial (Fin n) (Localization.Away (e f))) S) (toS : B →ₐ[R] S),
      (∀ {A : Type} [CommRing A] [Algebra R A] (φ₁ φ₂ : S →ₐ[R] A), φ₁.comp toS = φ₂.comp toS → φ₁ = φ₂) ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] [Algebra (Localization.Away (e f)) A] [IsScalarTower R (Localization.Away (e f)) A]
        (φ : B →ₐ[R] A), IsUnit (φ f) → ∃ ψ : S →ₐ[Localization.Away (e f)] A, (ψ.restrictScalars R).comp toS = φ := by sorry
