-- Prove2me | Theorems.hex_a2.hex_fa.Thm_MarshallHall_GeneralGrushko_foldedMarkedGraph_card_lt
-- name    : MarshallHall.GeneralGrushko.foldedMarkedGraph_card_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:31.773171+00:00
-- url     : https://prove2.me/theorems/a2fa80ae-ff28-585d-9af1-a5caa0efcbf3
-- title:
--   General Grushko: folded Marked Graph card lt
-- statement:
--   The General Grushko construction uses the folded Marked Graph card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1647-L1655
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1647-L1655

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

theorem MarshallHall.GeneralGrushko.foldedMarkedGraph_card_lt {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    {a b : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = a)
    (hab : a ≠ b)
    (q : @Quiver.Path V _ (allArrowTarget e₀) b)
    (hq : foldPathAvoid e₀ q) :
    Fintype.card (foldVertex a b) < Fintype.card V := by sorry
