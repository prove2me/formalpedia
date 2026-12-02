-- Prove2me | Theorems.hex_91.hex_f4.Thm_MarshallHall_GeneralGrushko_foldEdgePath_read
-- name    : MarshallHall.GeneralGrushko.foldEdgePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:32.965146+00:00
-- url     : https://prove2.me/theorems/91f4d243-706f-57ec-9855-cdbc831a6430
-- title:
--   General Grushko: fold Edge Path read
-- statement:
--   The General Grushko construction uses the fold Edge Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1406-L1444
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1406-L1444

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

theorem MarshallHall.GeneralGrushko.foldEdgePath_read {a b : V} (L : BinaryLabelling (G := G)
    (H := H) (V := V)) (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a) {x y : V} (e : x ⟶ y)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : L.pathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀)
      _ _
      (foldEdgePath e₀ ha e q hq)) = L.pathRead e.toPath := by sorry
