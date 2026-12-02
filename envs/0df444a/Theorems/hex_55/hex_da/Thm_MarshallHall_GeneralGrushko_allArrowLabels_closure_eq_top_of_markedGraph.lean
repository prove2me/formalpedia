-- Prove2me | Theorems.hex_55.hex_da.Thm_MarshallHall_GeneralGrushko_allArrowLabels_closure_eq_top_of_markedGraph
-- name    : MarshallHall.GeneralGrushko.allArrowLabels_closure_eq_top_of_markedGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:06.941218+00:00
-- url     : https://prove2.me/theorems/55da84dc-7098-5475-8427-64fd59815ab6
-- title:
--   General Grushko: all Arrow Labels closure eq top of marked Graph
-- statement:
--   The General Grushko construction uses the all Arrow Labels closure eq top of marked Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L514-L531
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L514-L531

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

theorem MarshallHall.GeneralGrushko.allArrowLabels_closure_eq_top_of_markedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hgen : M.IsGenerating) :
    Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
      separatedMap (allArrowLabel M.labeling e))) = ⊤ := by sorry
