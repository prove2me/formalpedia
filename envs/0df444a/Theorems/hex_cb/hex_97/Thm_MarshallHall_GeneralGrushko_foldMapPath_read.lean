-- Prove2me | Theorems.hex_cb.hex_97.Thm_MarshallHall_GeneralGrushko_foldMapPath_read
-- name    : MarshallHall.GeneralGrushko.foldMapPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:35.344181+00:00
-- url     : https://prove2.me/theorems/cb9754fe-f232-5c5c-8b70-769c65790d98
-- title:
--   General Grushko: fold Map Path read
-- statement:
--   The General Grushko construction uses the fold Map Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1446-L1485
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1446-L1485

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

theorem MarshallHall.GeneralGrushko.foldMapPath_read {a b : V} (L : BinaryLabelling (G := G)
    (H := H) (V := V)) (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q)
    (hread : L.pathRead q =
      (separatedMap (allArrowLabel L e₀))⁻¹) :
    ∀ {x y : V} (p : @Quiver.Path V _ x y),
      (@BinaryLabelling.pathRead G H (foldVertex a b)
        _ _ (foldQuiver e₀) (foldHasReverse e₀)
        (foldLabelling L e₀)
        _ _
        (foldMapPath e₀ ha q hq p)) = L.pathRead p := by sorry
