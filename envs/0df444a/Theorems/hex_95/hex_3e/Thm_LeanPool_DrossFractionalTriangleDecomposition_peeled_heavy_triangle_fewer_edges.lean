-- Prove2me | Theorems.hex_95.hex_3e.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_fewer_edges
-- name    : LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_fewer_edges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:22.461051+00:00
-- url     : https://prove2.me/theorems/953e8855-08cd-51e4-bb77-81ec036ef967
-- title:
--   Dross Fractional Triangle Decomposition: peeled heavy triangle fewer edges
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the peeled heavy triangle fewer edges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L25-L34
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L25-L34

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_fewer_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    (G.deleteEdges (triEdges {u, v, w})).edgeFinset.card < G.edgeFinset.card := by sorry
