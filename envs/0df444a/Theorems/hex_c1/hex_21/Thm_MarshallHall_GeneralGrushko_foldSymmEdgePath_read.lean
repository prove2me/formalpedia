-- Prove2me | Theorems.hex_c1.hex_21.Thm_MarshallHall_GeneralGrushko_foldSymmEdgePath_read
-- name    : MarshallHall.GeneralGrushko.foldSymmEdgePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:27.715329+00:00
-- url     : https://prove2.me/theorems/c121a2e9-8516-5e9b-9fce-259c4b65d3dd
-- title:
--   General Grushko: fold Symm Edge Path read
-- statement:
--   The General Grushko construction uses the fold Symm Edge Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1257-L1357
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1257-L1357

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

theorem MarshallHall.GeneralGrushko.foldSymmEdgePath_read {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV)
      ((@Quiver.Symmetrify.of V qV).obj (allArrowTarget e₀))
      ((@Quiver.Symmetrify.of V qV).obj b))
    (hq : foldSymmPathAvoid e₀ q)
    (hread : L.symmPathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀) _ _
      (foldSymmEdgePath e₀ ha e q hq)) =
      separatedMap (L.symmLabel e) := by sorry
