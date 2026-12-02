-- Prove2me | Theorems.hex_76.hex_1b.Thm_SquareMaximality_Dual_treeCount_add_edge_eq_add_abTwoForestCount
-- name    : SquareMaximality.Dual.treeCount_add_edge_eq_add_abTwoForestCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:14.169257+00:00
-- url     : https://prove2.me/theorems/761b92a9-d833-5851-b22c-38711694dd84
-- title:
--   Dual: tree Count add edge eq add ab Two Forest Count
-- statement:
--   The Dual construction uses the tree Count add edge eq add ab Two Forest Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L397-L404
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L397-L404

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.treeCount_add_edge_eq_add_abTwoForestCount
    {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    (hG : G.Connected) (hab : a ≠ b) (hnotadj : ¬G.Adj a b) :
    treeCount (G ⊔ SimpleGraph.edge a b) =
      treeCount G + abTwoForestCount G a b := by sorry
