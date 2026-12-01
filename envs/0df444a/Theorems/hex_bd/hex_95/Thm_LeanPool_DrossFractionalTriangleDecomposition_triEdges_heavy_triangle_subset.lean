-- Prove2me | Theorems.hex_bd.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_heavy_triangle_subset
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triEdges_heavy_triangle_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:31:43.293051+00:00
-- url     : https://prove2.me/theorems/bd95f986-1dfc-5e75-b468-6b49d85be029
-- title:
--   Dross Fractional Triangle Decomposition: tri Edges heavy triangle subset
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the tri Edges heavy triangle subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingGeometry.lean#L30-L40
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingGeometry.lean#L30-L40

module
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
public import Aesop
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*}

theorem LeanPool.DrossFractionalTriangleDecomposition.triEdges_heavy_triangle_subset (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    triEdges {u, v, w} ⊆ G.edgeFinset := by sorry
