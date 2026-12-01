-- Prove2me | Theorems.hex_73.hex_05.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_of_minDegree_eq_card_sub_one
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triThrough_of_minDegree_eq_card_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:08.563434+00:00
-- url     : https://prove2.me/theorems/7305d07c-5243-58c8-8b7e-68d2887d6ef8
-- title:
--   Dross Fractional Triangle Decomposition: tri Through of min Degree eq card sub one
-- statement:
--   In the complete case, an edge belongs to precisely `n - 2` triangles.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L67-L90
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L67-L90

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triThrough_of_minDegree_eq_card_sub_one (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    triThrough G e = Fintype.card V - 2 := by sorry
