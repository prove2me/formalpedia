-- Prove2me | Theorems.hex_7f.hex_17.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_markedGraph
-- name    : MarshallHall.GeneralGrushko.exists_separated_generators_of_markedGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:30.742673+00:00
-- url     : https://prove2.me/theorems/7f17f7be-54e2-5ee6-a94e-d85f2e6133e8
-- title:
--   General Grushko: exists separated generators of marked Graph
-- statement:
--   The General Grushko construction uses the exists separated generators of marked Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L533-L554
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L533-L554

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

theorem MarshallHall.GeneralGrushko.exists_separated_generators_of_markedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hgen : M.IsGenerating) :
    ∃ s : Fin (Fintype.card (AllArrow (V := V))) → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by sorry
