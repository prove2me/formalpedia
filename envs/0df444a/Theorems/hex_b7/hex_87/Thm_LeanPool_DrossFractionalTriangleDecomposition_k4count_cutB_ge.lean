-- Prove2me | Theorems.hex_b7.hex_87.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4count_cutB_ge
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4count_cutB_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:17.417266+00:00
-- url     : https://prove2.me/theorems/b7878134-822f-5a3c-aac5-2f80b9e53368
-- title:
--   Dross Fractional Triangle Decomposition: k4count cut B ge
-- statement:
--   An A-side edge has at least its total partner count minus |A| partners in B.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L51-L67
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L51-L67

module
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4count_cutB_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    (numK4Through G u v : ℝ) - ((cutA G wΔ C).card : ℝ) ≤
      (((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card : ℝ) := by sorry
