-- Prove2me | Theorems.hex_cc.hex_e6.Thm_LeanPool_DrossFractionalTriangleDecomposition_heavy_triangle_vertices_distinct
-- name    : LeanPool.DrossFractionalTriangleDecomposition.heavy_triangle_vertices_distinct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:31:43.254157+00:00
-- url     : https://prove2.me/theorems/cce6091b-c0cb-5c05-985d-ca4373e39bef
-- title:
--   Dross Fractional Triangle Decomposition: heavy triangle vertices distinct
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the heavy triangle vertices distinct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingGeometry.lean#L25-L28
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingGeometry.lean#L25-L28

module
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
public import Aesop
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*}

theorem LeanPool.DrossFractionalTriangleDecomposition.heavy_triangle_vertices_distinct (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    u ≠ v ∧ u ≠ w ∧ v ≠ w := by sorry
