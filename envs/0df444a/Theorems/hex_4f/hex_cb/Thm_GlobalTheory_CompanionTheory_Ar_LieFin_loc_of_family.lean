-- Prove2me | Theorems.hex_4f.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_loc_of_family
-- name    : GlobalTheory.CompanionTheory.Ar.LieFin.loc_of_family
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:01:36.547363+00:00
-- url     : https://prove2.me/theorems/4fcbe22e-d2c2-4d01-8f06-3e7f46d31b28
-- title:
--   Lie Fin: loc of family
-- statement:
--   The Lie Fin construction uses the loc of family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L131-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean#L131-L213

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]

theorem GlobalTheory.CompanionTheory.Ar.LieFin.loc_of_family {R : Type} [CommRing R] (x : Sp R ⟶ S) {J : Type} [Finite J] (f : J → R)
    (hf : Ideal.span (Set.range f) = ⊤) {E : Type} [AddCommGroup E] [Module R E] (M : LieModel G x E)
    (F : Idx f → Type) [∀ g, AddCommGroup (F g)] [∀ g, Module R (F g)]
    [∀ g : Idx f, Module (Localization.Away g.1) (F g)]
    [∀ g : Idx f, IsScalarTower R (Localization.Away g.1) (F g)]
    (mg : ∀ g : Idx f, LieModel G (ptAt x g.1) (F g))
    (hqc : ∀ (g g' : Idx f) (h : g.1 ∣ g'.1) (t : R), g'.1 = g.1 * t → ∀ r : F g →ₗ[R] F g',
      (∀ y, ((mg g').pt (r y)).left = spMap (dualMap (cmap h).toRingHom) ≫ ((mg g).pt y).left) →
      IsLocalizedModule (Submonoid.powers t) r) :
    ∃ ρ : ∀ g, E →ₗ[R] F g,
      (∀ g e, ((mg g).pt (ρ g e)).left = spMap (dualMap (algebraMap R (Localization.Away g.1))) ≫ (M.pt e).left) ∧
      ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (ρ ⟨f i, i, dvd_rfl⟩) := by sorry
