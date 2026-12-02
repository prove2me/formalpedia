-- Prove2me | Theorems.hex_4c.hex_5b.Thm_MarshallHall_GeneralGrushko_foldSymmMapPath_read
-- name    : MarshallHall.GeneralGrushko.foldSymmMapPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:30.942437+00:00
-- url     : https://prove2.me/theorems/4c5bb38e-a5d1-591b-a73a-cc7ca339a5df
-- title:
--   General Grushko: fold Symm Map Path read
-- statement:
--   The General Grushko construction uses the fold Symm Map Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1359-L1404
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1359-L1404

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldSymmMapPath_read {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    ∀ {x y : Symmetrify V}
      (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y),
      (@BinaryLabelling.pathRead G H (foldVertex a b)
        _ _ (foldQuiver e₀) (foldHasReverse e₀)
        (foldLabelling L e₀) _ _
        (foldSymmMapPath e₀ ha q hq p)) = L.symmPathRead p := by sorry
