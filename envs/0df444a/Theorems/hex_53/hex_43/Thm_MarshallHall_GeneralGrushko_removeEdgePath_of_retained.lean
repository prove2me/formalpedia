-- Prove2me | Theorems.hex_53.hex_43.Thm_MarshallHall_GeneralGrushko_removeEdgePath_of_retained
-- name    : MarshallHall.GeneralGrushko.removeEdgePath_of_retained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:37.439168+00:00
-- url     : https://prove2.me/theorems/53439d76-6e15-5e4e-b0a4-689130d93493
-- title:
--   General Grushko: remove Edge Path of retained
-- statement:
--   The General Grushko construction uses the remove Edge Path of retained property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L608-L616
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L608-L616

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removeEdgePath_of_retained {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y : V} (e : x ⟶ y)
    (he₀ : allArrowOf e ≠ e₀)
    (her : allArrowOf e ≠ allArrowReverse e₀) :
    removeEdgePath e₀ ha hn e =
      @Quiver.Hom.toPath (RemovedVertex v) (removeQuiver e₀ ha hn)
        _ _ (removeEdgeOf e₀ ha hn e he₀ her) := by sorry
