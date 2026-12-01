-- Prove2me | Theorems.hex_b1.hex_29.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_degree_add_two
-- name    : LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_degree_add_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:06.314724+00:00
-- url     : https://prove2.me/theorems/b1294ddc-a7e6-52a7-97c7-a55060f0f135
-- title:
--   Dross Fractional Triangle Decomposition: peeled heavy triangle degree add two
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the peeled heavy triangle degree add two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingDegree.lean#L25-L75
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingDegree.lean#L25-L75

module
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_degree_add_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w x : V} :
    G.degree x ≤ (G.deleteEdges (triEdges {u, v, w})).degree x + 2 := by sorry
