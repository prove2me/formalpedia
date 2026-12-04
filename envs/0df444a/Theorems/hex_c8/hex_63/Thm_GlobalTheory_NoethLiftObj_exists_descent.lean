-- Prove2me | Theorems.hex_c8.hex_63.Thm_GlobalTheory_NoethLiftObj_exists_descent
-- name    : GlobalTheory.NoethLiftObj.exists_descent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:44.971264+00:00
-- url     : https://prove2.me/theorems/c86318e1-2e3b-5297-b03c-6e2ea6c4371b
-- title:
--   Noeth Lift Obj: exists descent
-- statement:
--   The Noeth Lift Obj construction uses the exists descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrothendieckMessingLiftOfNoetherianCase.lean#L70-L89

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckMessingLiftOfNoetherianCase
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published
  GlobalTheory.Published.GrothendieckMessing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NoethLiftObj
open Module
variable {S R S₀ R₀ : Type} [CommRing S] [CommRing R] [CommRing S₀] [CommRing R₀]
  {P P' P₀ P₀' : Type*} [AddCommGroup P] [Module S P] [AddCommGroup P'] [Module R P']
  [AddCommGroup P₀] [Module S₀ P₀] [AddCommGroup P₀'] [Module R₀ P₀']

theorem GlobalTheory.NoethLiftObj.exists_descent {τ : S →+* S₀} {σ₁ : S₀ →+* R} {σ : S →+* R} (hσ : ∀ a, σ₁ (τ a) = σ a)
    {n : ℕ} {p : Fin n → P} {l : Fin n → Dual S P} (hp : ∀ c, ∑ i, l i c • p i = c)
    (f : P →ₛₗ[σ] P') (hf : Submodule.span R (Set.range f) = ⊤)
    {l' : Fin n → Dual R P'} (hl : ∀ i c, l' i (f c) = σ (l i c))
    (e : Dual R P' →ₗ[R] Dual R P') (b : Fin n → Fin n → S₀) (hb : ∀ i j, σ₁ (b i j) = e (l' i) (f (p j)))
    (f₀ : P →ₛₗ[τ] P₀) (h₀ : Submodule.span S₀ (Set.range f₀) = ⊤)
    (h₀' : ∀ x : Dual S P, ∃ x' : Dual S₀ P₀, ∀ c, x' (f₀ c) = τ (x c))
    (f₁ : P₀ →ₛₗ[σ₁] P') (hc : ∀ c, f₁ (f₀ c) = f c) :
    ∃ e₁ : Dual S₀ P₀ →ₗ[S₀] Dual S₀ P₀, ∀ (x : Dual S₀ P₀) (x' : Dual R P'),
      (∀ c, x' (f₁ c) = σ₁ (x c)) → ∀ c, e x' (f₁ c) = σ₁ (e₁ x c) := by sorry
