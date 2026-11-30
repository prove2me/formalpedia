-- Prove2me | Theorems.hex_4d.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_push_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.push_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:23.08674+00:00
-- url     : https://prove2.me/theorems/4d50d3a4-89e1-5249-8009-46329ed31956
-- title:
--   Cochars BC: push eq
-- statement:
--   The Cochars BC construction uses the push eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L36-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L36-L57

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_22.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
open GlobalTheory.CompanionTheory.Ar.TorusModel

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.push_eq {L L' : Type} [Field L] [Field L'] (e : L →+* L') {G : Over (Sp L)} {G' : Over (Sp L')} [GrpObj G]
    [GrpObj G'] (φ : G'.left ⟶ G.left) {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (i : splitTorus (Sp L) X ⟶ G) (i' : splitTorus (Sp L') X' ⟶ G') (κ : X ≃+ X')
    (hκ : ∀ (A : Type) [CommRing A] (a : Sp A ⟶ Sp L') (t' : Over.mk a ⟶ splitTorus (Sp L') X')
      (t : Over.mk (a ≫ spMap e) ⟶ splitTorus (Sp L) X), (∀ χ, charVal t χ = charVal t' (κ χ)) →
        (t' ≫ i').left ≫ φ = (t ≫ i).left)
    (MT : LieModel (splitTorus (Sp L) X) (𝟙 _) (X →+ L)) (hMT : IsCocharLie MT)
    (MT' : LieModel (splitTorus (Sp L') X') (𝟙 _) (X' →+ L')) (hMT' : IsCocharLie MT') (δ : X →+ ℤ) :
    (MT'.pt ((Int.castAddHom L').comp (δ.comp κ.symm.toAddMonoidHom)) ≫ i').left ≫ φ =
      spMap (dualMap e) ≫ (MT.pt ((Int.castAddHom L).comp δ) ≫ i).left := by sorry
