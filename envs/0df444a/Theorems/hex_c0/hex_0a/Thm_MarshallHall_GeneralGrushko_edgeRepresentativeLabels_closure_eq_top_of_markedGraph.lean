-- Prove2me | Theorems.hex_c0.hex_0a.Thm_MarshallHall_GeneralGrushko_edgeRepresentativeLabels_closure_eq_top_of_markedGraph
-- name    : MarshallHall.GeneralGrushko.edgeRepresentativeLabels_closure_eq_top_of_markedGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:57.371422+00:00
-- url     : https://prove2.me/theorems/c00af623-e03e-5d02-b978-b8ded5bc1801
-- title:
--   General Grushko: edge Representative Labels closure eq top of marked Graph
-- statement:
--   The General Grushko construction uses the edge Representative Labels closure eq top of marked Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L190-L218
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L190-L218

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

theorem MarshallHall.GeneralGrushko.edgeRepresentativeLabels_closure_eq_top_of_markedGraph {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating) :
    Subgroup.closure (Set.range (fun e : EdgeRepresentative (V := V) =>
      separatedMap (edgeRepresentativeLabel M.labeling e))) = ⊤ := by sorry
