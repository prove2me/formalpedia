-- Prove2me | Theorems.hex_d6.hex_84.Thm_SquareMaximality_Dual_vacancyContractedTreeCutDegreeEven
-- name    : SquareMaximality.Dual.vacancyContractedTreeCutDegreeEven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:33.827006+00:00
-- url     : https://prove2.me/theorems/d684c015-ec84-529f-8da4-e5135080f938
-- title:
--   Dual: vacancy Contracted Tree Cut Degree Even
-- statement:
--   Every contracted vertex has even degree in the tree labels over such a
--   retained-primal cut.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L4978-L5003
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L4978-L5003

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.vacancyContractedTreeCutDegreeEven
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree)
    (C : Set {p : Point // p ∈ D})
    (hcutSubset : ∀ p : (inducedGrid D).edgeSet,
      sym2CrossesSet C p.1 →
        p ∈ vacancyContractedTreeDeletionEdges hR hS hD hdelete T)
    (c : ((rectangleDual (R + 1) (S + 1)).simpleGraphOn
      (vacancyDualEdges X : Set (RectangleEdge (R + 1) (S + 1)))).ConnectedComponent) :
    Even (Nat.card (SelectedIncidentLabels
      ((rectangleDual (R + 1) (S + 1)).contract (vacancyDualEdges X))
      (vacancyContractedTreeCutLabels hR hS hD hdelete T C) c)) := by sorry
