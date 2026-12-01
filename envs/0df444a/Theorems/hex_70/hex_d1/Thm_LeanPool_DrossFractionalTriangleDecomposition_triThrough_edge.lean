-- Prove2me | Theorems.hex_70.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_edge
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triThrough_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:42.548123+00:00
-- url     : https://prove2.me/theorems/70d18f89-31e6-5b75-8e21-295dc58f418b
-- title:
--   Dross Fractional Triangle Decomposition: tri Through edge
-- statement:
--   **Bridge T_e = codeg.** The number of triangles through an edge `uv` equals the number of
--   common neighbours of `u` and `v` (Dross's `Tₑ`). This links `triThrough` to A6 (`Spine`).
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L79-L138
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L79-L138

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triThrough_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    triThrough G (s(u, v)) = codeg G u v := by sorry
