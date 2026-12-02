-- Prove2me | Theorems.hex_d4.hex_26.Thm_MarshallHall_GeneralGrushko_removePath_cons
-- name    : MarshallHall.GeneralGrushko.removePath_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:25.412031+00:00
-- url     : https://prove2.me/theorems/d4269842-a7fe-5d02-ae98-782d1ab30c1d
-- title:
--   General Grushko: remove Path cons
-- statement:
--   The General Grushko construction uses the remove Path cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L639-L645
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L639-L645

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

theorem MarshallHall.GeneralGrushko.removePath_cons {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x y z : V} (p : @Quiver.Path V qV x y) (e : y ⟶ z) :
    removePath e₀ ha hn (Path.cons p e) =
      @Quiver.Path.comp (RemovedVertex v) (removeQuiver e₀ ha hn) _ _ _
        (removePath e₀ ha hn p) (removeEdgePath e₀ ha hn e) := by sorry
