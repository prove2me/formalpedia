-- Prove2me | Theorems.hex_ae.hex_e1.Thm_MarshallHall_GeneralGrushko_foldReverseFree
-- name    : MarshallHall.GeneralGrushko.foldReverseFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:21:12.974103+00:00
-- url     : https://prove2.me/theorems/aee1ac85-c687-5c0e-9d27-826cfd0cc978
-- title:
--   General Grushko: fold Reverse Free
-- statement:
--   The General Grushko construction uses the fold Reverse Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L35-L48
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L35-L48

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.foldReverseFree {a b : V} (e₀ : AllArrow (V := V))
    (hfree : ReverseFree (V := V)) :
    letI : Fintype (foldVertex a b) := foldVertexFintype a b
    letI : Quiver (foldVertex a b) := foldQuiver e₀
    letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
    letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
      foldQuiverHomFintype e₀ x y
    ReverseFree (V := foldVertex a b) := by sorry
