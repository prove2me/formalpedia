-- Prove2me | Theorems.hex_78.hex_fd.Thm_LeanPool_DrossFractionalTriangleDecomposition_triangle_indicator_sum
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triangle_indicator_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:26.749685+00:00
-- url     : https://prove2.me/theorems/78fd9002-f11c-55d0-b88f-6d6c34670463
-- title:
--   Dross Fractional Triangle Decomposition: triangle indicator sum
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the triangle indicator sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L68-L81
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L68-L81

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triangle_indicator_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3,
      if e ∈ triEdges t then (if t = {u, v, w} then (1 : ℝ) else 0) else 0) =
      if e ∈ triEdges {u, v, w} then 1 else 0 := by sorry
