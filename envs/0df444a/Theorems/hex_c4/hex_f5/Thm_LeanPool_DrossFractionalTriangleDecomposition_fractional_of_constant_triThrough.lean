-- Prove2me | Theorems.hex_c4.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_fractional_of_constant_triThrough
-- name    : LeanPool.DrossFractionalTriangleDecomposition.fractional_of_constant_triThrough
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:29:31.59703+00:00
-- url     : https://prove2.me/theorems/c4f5379e-516b-54e1-ba70-2b04a06ffbdf
-- title:
--   Dross Fractional Triangle Decomposition: fractional of constant tri Through
-- statement:
--   If all edges lie in exactly the same positive number of triangles,
--   the constant reciprocal weight is a fractional triangle decomposition.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DenseBase.lean#L27-L36
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DenseBase.lean#L27-L36

module
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Mathlib.Tactic.Positivity
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.fractional_of_constant_triThrough (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : ℕ) (hT : 0 < T) (hconst : ∀ e ∈ G.edgeFinset, triThrough G e = T) :
    FractionalTriangleDecomp G := by sorry
