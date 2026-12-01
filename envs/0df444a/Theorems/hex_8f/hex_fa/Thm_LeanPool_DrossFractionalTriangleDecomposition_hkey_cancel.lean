-- Prove2me | Theorems.hex_8f.hex_fa.Thm_LeanPool_DrossFractionalTriangleDecomposition_hkey_cancel
-- name    : LeanPool.DrossFractionalTriangleDecomposition.hkey_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:25:43.128155+00:00
-- url     : https://prove2.me/theorems/8ffada29-96a0-506c-b233-53353263407c
-- title:
--   Dross Fractional Triangle Decomposition: hkey cancel
-- statement:
--   The off-root transfer terms cancel in pairs.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Cancellation.lean#L26-L95
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/Cancellation.lean#L26-L95

module
public import Definitions.hex_b3.hex_bd.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.hkey_cancel (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e'' ∈ (triEdges t).erase e, ∑ e' : Sym2 V,
        if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
          F.f (Ghat.edge e'') (Ghat.edge e') else 0) else 0) = 0 := by sorry
