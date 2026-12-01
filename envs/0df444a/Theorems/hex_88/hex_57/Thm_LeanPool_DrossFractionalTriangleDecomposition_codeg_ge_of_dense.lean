-- Prove2me | Theorems.hex_88.hex_57.Thm_LeanPool_DrossFractionalTriangleDecomposition_codeg_ge_of_dense
-- name    : LeanPool.DrossFractionalTriangleDecomposition.codeg_ge_of_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:32.761668+00:00
-- url     : https://prove2.me/theorems/8857dc69-6e8e-5aa4-a0a4-7a7e386a597c
-- title:
--   Dross Fractional Triangle Decomposition: codeg ge of dense
-- statement:
--   **Codegree lower bound.** In a dense graph (`δ ≥ (9/10)n`), adjacent vertices have at least
--   `(8/10)n` common neighbours — Dross's `Tₑ ≥ n − 2δn` bound (`δ = 1/10`).
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L58-L70
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L58-L70

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.codeg_ge_of_dense (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (u v : V) :
    8 * Fintype.card V ≤ 10 * codeg G u v := by sorry
