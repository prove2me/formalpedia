-- Prove2me | Theorems.hex_5e.hex_24.Thm_SquareMaximality_Dual_vacancyPrimalComplementGraph_connected
-- name    : SquareMaximality.Dual.vacancyPrimalComplementGraph_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:32.503155+00:00
-- url     : https://prove2.me/theorems/5e249cab-ca9c-515e-b798-0fb0e173ceab
-- title:
--   Dual: vacancy Primal Complement Graph connected
-- statement:
--   The retained primal mates complementary to an arbitrary tree of the
--   dual contraction are connected.  This is the deletion/contraction analogue
--   of the reverse half of rectangle tree-complement duality: a disconnected
--   complement would exhibit a nonempty even subgraph of the dual tree.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5024-L5121
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L5024-L5121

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

theorem SquareMaximality.Dual.vacancyPrimalComplementGraph_connected
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    (vacancyPrimalComplementGraph hR hS hD hdelete T).Connected := by sorry
