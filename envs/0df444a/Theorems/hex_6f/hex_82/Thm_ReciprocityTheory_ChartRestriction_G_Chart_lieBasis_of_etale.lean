-- Prove2me | Theorems.hex_6f.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Chart_lieBasis_of_etale
-- name    : ReciprocityTheory.ChartRestriction.G.Chart.lieBasis_of_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:06.030396+00:00
-- url     : https://prove2.me/theorems/6f82e9db-0dcc-559a-aa58-792c42667d34
-- title:
--   Chart: lie Basis of etale
-- statement:
--   The Chart construction uses the lie Basis of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L16-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L16-L82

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
set_option maxHeartbeats 1000000

theorem ReciprocityTheory.ChartRestriction.G.Chart.lieBasis_of_etale {S : Type} [CommRing S] [Algebra R S] {n : ℕ} [Algebra (MvPolynomial (Fin n) R) S]
    [IsScalarTower R (MvPolynomial (Fin n) R) S] [Algebra.FormallyEtale (MvPolynomial (Fin n) R) S] (ε' : S →ₐ[R] R)
    (y₀ : sp (R₀ := R) S ⟶ G) (h₀ : spMap ε' ≫ y₀ = 1)
    (locExt : ∀ φ₁ φ₂ : S →ₐ[R] DualNumber R, spMap φ₁ ≫ y₀ = spMap φ₂ ≫ y₀ → φ₁ = φ₂)
    (up : ∀ {A : Type} [CommRing A] [Algebra R A] (aug : A →ₐ[R] R), IsNilpotent (RingHom.ker aug) →
      ∀ y : sp (R₀ := R) A ⟶ G, spMap aug ≫ y = 1 → ∃ ψ : S →ₐ[R] A, aug.comp ψ = ε' ∧ y = spMap ψ ≫ y₀) :
    ∃ v : Fin n → (Geo.Tor.epsR R ⟶ G), Geo.Tor.IsLieBasis v := by sorry
