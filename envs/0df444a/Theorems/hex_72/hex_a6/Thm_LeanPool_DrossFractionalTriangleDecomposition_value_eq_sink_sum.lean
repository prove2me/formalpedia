-- Prove2me | Theorems.hex_72.hex_a6.Thm_LeanPool_DrossFractionalTriangleDecomposition_value_eq_sink_sum
-- name    : LeanPool.DrossFractionalTriangleDecomposition.value_eq_sink_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:47.657457+00:00
-- url     : https://prove2.me/theorems/72a6c6c7-bb7c-508c-b5f9-b97ad055dea9
-- title:
--   Dross Fractional Triangle Decomposition: value eq sink sum
-- statement:
--   The flow value also equals the total flow into the sink from edge nodes.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L170-L209
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L170-L209

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.value_eq_sink_sum (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) :
    F.value = ∑ e : Sym2 V, F.f (Ghat.edge e) Ghat.snk := by sorry
