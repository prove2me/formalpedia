-- Prove2me | Theorems.hex_b0.hex_e0.Thm_LeanPool_DrossFractionalTriangleDecomposition_balance
-- name    : LeanPool.DrossFractionalTriangleDecomposition.balance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:41.918477+00:00
-- url     : https://prove2.me/theorems/b0e042ea-6399-58a3-887c-58ab3959fa06
-- title:
--   Dross Fractional Triangle Decomposition: balance
-- statement:
--   The balanced initial weight makes the signed source excess sum to zero.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L99-L112
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L99-L112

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

theorem LeanPool.DrossFractionalTriangleDecomposition.balance (G : SimpleGraph V) [DecidableRel G.Adj] {wΔ : ℝ}
    (hT : 0 < (G.cliqueFinset 3).card)
    (hwΔ : wΔ = (G.edgeFinset.card : ℝ) / (3 * (G.cliqueFinset 3).card)) :
    ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0 := by sorry
