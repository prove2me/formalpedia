-- Prove2me | Theorems.hex_56.hex_98.Thm_MarshallHall_GeneralGrushko_symmPathEdges_comp
-- name    : MarshallHall.GeneralGrushko.symmPathEdges_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:13.039178+00:00
-- url     : https://prove2.me/theorems/5698b575-d460-54f2-9f51-b30690eece96
-- title:
--   General Grushko: symm Path Edges comp
-- statement:
--   The General Grushko construction uses the symm Path Edges comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L895-L904
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L895-L904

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

theorem MarshallHall.GeneralGrushko.symmPathEdges_comp {a b : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) a b) :
    ∀ {c : Symmetrify V}
      (q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) b c),
      symmPathEdges (qV := qV) (p.comp q) =
        symmPathEdges (qV := qV) p ++ symmPathEdges (qV := qV) q
  := by sorry
