-- Prove2me | Theorems.hex_c4.hex_1d.Thm_LeanPool_DrossFractionalTriangleDecomposition_sinkflow_zero_of_notMem
-- name    : LeanPool.DrossFractionalTriangleDecomposition.sinkflow_zero_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:15.851238+00:00
-- url     : https://prove2.me/theorems/c41d3f2e-de8c-54f6-9387-9c9347c05934
-- title:
--   Dross Fractional Triangle Decomposition: sinkflow zero of not Mem
-- statement:
--   At a non-edge node the flow to the sink vanishes.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L95-L129
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L95-L129

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.sinkflow_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    [Fintype V]
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    F.f (Ghat.edge e) Ghat.snk = 0 := by sorry
