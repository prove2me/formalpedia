-- Prove2me | Theorems.hex_c0.hex_be.Thm_LeanPool_DrossFractionalTriangleDecomposition_flow_zero_off_k4pair
-- name    : LeanPool.DrossFractionalTriangleDecomposition.flow_zero_off_k4pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:48.760981+00:00
-- url     : https://prove2.me/theorems/c0be4be3-4128-5ed7-bdec-d1d36d2d22f6
-- title:
--   Dross Fractional Triangle Decomposition: flow zero off k4pair
-- statement:
--   K₄-ineligible arcs have zero flow, by zero capacity in both directions.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L111-L125
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L111-L125

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.flow_zero_off_k4pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (x y : Sym2 V) (hxy : ¬ K4pair G x y) :
    F.f (Ghat.edge x) (Ghat.edge y) = 0 := by sorry
