-- Prove2me | Theorems.hex_c1.hex_18.Thm_LeanPool_DrossFractionalTriangleDecomposition_capacity_lower_bound
-- name    : LeanPool.DrossFractionalTriangleDecomposition.capacity_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:56.976926+00:00
-- url     : https://prove2.me/theorems/c118f3e5-6cf0-5691-a856-c7eabb76e8d2
-- title:
--   Dross Fractional Triangle Decomposition: capacity lower bound
-- statement:
--   **Capacity decomposition (lower bound).** The capacity of any s–t cut is at least the sum of
--   its three arc families: source→B, A→sink, and the K₄ arcs from A to B. (Non-edge nodes and the
--   `src→snk` arc only add nonnegative slack, hence a lower bound.)
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutCapacity.lean#L37-L117
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutCapacity.lean#L37-L117

module
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.capacity_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    (∑ e ∈ cutB G wΔ C, max ((triThrough G e : ℝ) * wΔ - 1) 0)
      + (∑ e ∈ cutA G wΔ C, max (1 - (triThrough G e : ℝ) * wΔ) 0)
      + (∑ e ∈ cutA G wΔ C, ∑ e' ∈ cutB G wΔ C,
          if K4pair G e e' then max (cc G wΔ) 0 else 0)
      ≤ C.capacity := by sorry
