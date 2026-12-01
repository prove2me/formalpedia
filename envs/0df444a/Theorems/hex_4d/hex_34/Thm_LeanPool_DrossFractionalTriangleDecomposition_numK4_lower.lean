-- Prove2me | Theorems.hex_4d.hex_34.Thm_LeanPool_DrossFractionalTriangleDecomposition_numK4_lower
-- name    : LeanPool.DrossFractionalTriangleDecomposition.numK4_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:31.783+00:00
-- url     : https://prove2.me/theorems/4d34b408-a915-5379-87fc-4703a458aa14
-- title:
--   Dross Fractional Triangle Decomposition: num K4 lower
-- statement:
--   **A6 in real form, per edge.** For an edge `uv`, the K₄ count through it dominates
--   `Tₑ(Tₑ − n/10)/2` (`Tₑ = triThrough`). Combines A6 (`k4_lower_bound`), `triThrough_edge`, and
--   the codegree bound, with the Nat→ℝ casting justified by `codeg ≥ d`.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L75-L97
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L75-L97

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

theorem LeanPool.DrossFractionalTriangleDecomposition.numK4_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) {u v : V} (huv : G.Adj u v) :
    (triThrough G (s(u, v)) : ℝ) * ((triThrough G (s(u, v)) : ℝ) - (Fintype.card V : ℝ) / 10)
      ≤ 2 * (numK4Through G u v : ℝ) := by sorry
