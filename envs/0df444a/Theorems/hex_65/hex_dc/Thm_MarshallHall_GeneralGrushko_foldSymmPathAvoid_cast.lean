-- Prove2me | Theorems.hex_65.hex_dc.Thm_MarshallHall_GeneralGrushko_foldSymmPathAvoid_cast
-- name    : MarshallHall.GeneralGrushko.foldSymmPathAvoid_cast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:21.886245+00:00
-- url     : https://prove2.me/theorems/65dcfcbb-524a-5f73-9ec4-76df02b3f491
-- title:
--   General Grushko: fold Symm Path Avoid cast
-- statement:
--   The General Grushko construction uses the fold Symm Path Avoid cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L978-L983
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L978-L983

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

theorem MarshallHall.GeneralGrushko.foldSymmPathAvoid_cast {e₀ : AllArrow (V := V)}
    {x y x' y' : Symmetrify V} (hx : x = x') (hy : y = y')
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    foldSymmPathAvoid e₀ (p.cast hx hy) ↔ foldSymmPathAvoid e₀ p := by sorry
