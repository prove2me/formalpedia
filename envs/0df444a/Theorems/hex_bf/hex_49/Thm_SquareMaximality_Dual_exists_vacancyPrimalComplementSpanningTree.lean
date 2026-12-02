-- Prove2me | Theorems.hex_bf.hex_49.Thm_SquareMaximality_Dual_exists_vacancyPrimalComplementSpanningTree
-- name    : SquareMaximality.Dual.exists_vacancyPrimalComplementSpanningTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:33.90415+00:00
-- url     : https://prove2.me/theorems/bf4976a8-9be9-58ab-917e-7d591da88e54
-- title:
--   Dual: exists vacancy Primal Complement Spanning Tree
-- statement:
--   A contracted-dual tree therefore admits a retained-grid spanning tree
--   whose every edge is complementary to it.  This existential form avoids any
--   choice- or finite-instance commitments in downstream minor constructions.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5190-L5205
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5190-L5205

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

theorem SquareMaximality.Dual.exists_vacancyPrimalComplementSpanningTree
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    ∃ U : SimpleSpanningTreeType (inducedGrid D),
      U.1 ≤ vacancyPrimalComplementGraph hR hS hD hdelete T := by sorry
