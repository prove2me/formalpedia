-- Prove2me | Theorems.hex_76.hex_b6.Thm_ModelDimension_Tan_span_eig
-- name    : ModelDimension.Tan.span_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:54.476586+00:00
-- url     : https://prove2.me/theorems/76b65d68-4b7d-4d18-b734-9b73101d7a8d
-- title:
--   Tan: span eig
-- statement:
--   The Tan construction uses the span eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L134-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L134-L185

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
variable [IsCommMonObj G] [Algebra R F]

theorem ModelDimension.Tan.span_eig (hinj : Function.Injective (algebraMap R F)) (z : Spec (CommRingCat.of R) ⟶ X)
    (x : Spec (CommRingCat.of F) ⟶ X) (hx : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x)
    {Li : Type} [AddCommGroup Li] [Module F Li] [Module R Li] [IsScalarTower R F Li] (M : LieModel G x Li)
    {O : Type} [CommRing O] (act : O → (G ⟶ G)) (hA : ∀ a, IsMonHom (act a)) (ρ : O →+* Module.End F Li)
    (hρ : M.IsActOf act ρ) (σ : O →+* R) (σ' : O →+* F) (hσ : ∀ a, σ' a = algebraMap R F (σ a))
    {r : ℕ} (ub : Fin r → (epsAt z ⟶ G)) (hut : ∀ i, IsTanAt G z (ub i))
    (hue : ∀ i a, ub i ≫ act a = sc z (σ a) ≫ ub i)
    (hub : ∀ v : epsAt z ⟶ G, IsTanAt G z v → (∀ a, v ≫ act a = sc z (σ a) ≫ v) →
      ∃ cf : Fin r → R, v = (List.ofFn fun i => sc z (cf i) ≫ ub i).prod) :
    ∃ w : Fin r → Li, (∀ i, (M.pt (w i)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R F))) ≫ (ub i).left) ∧
      ∀ e : Li, ((∃ v : epsAt z ⟶ G, IsTanAt G z v ∧
        (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R F))) ≫ v.left) ∧ e ∈ eigSp ρ σ') ↔
        e ∈ Submodule.span R (Set.range w) := by sorry
