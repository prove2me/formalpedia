-- Prove2me | Theorems.hex_91.hex_f6.Thm_LeanPool_DrossFractionalTriangleDecomposition_srcCut_capacity
-- name    : LeanPool.DrossFractionalTriangleDecomposition.srcCut_capacity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:29:17.139157+00:00
-- url     : https://prove2.me/theorems/91f6f65d-6715-5202-a460-bf1198cc773c
-- title:
--   Dross Fractional Triangle Decomposition: src Cut capacity
-- statement:
--   The source cut has capacity exactly the network demand.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactFlow.lean#L25-L40
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactFlow.lean#L25-L40

module
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.srcCut_capacity (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ) :
    (⟨{Ghat.src}, by simp [drossNet], by simp [drossNet]⟩ :
      Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)).capacity = demand G wΔ := by sorry
