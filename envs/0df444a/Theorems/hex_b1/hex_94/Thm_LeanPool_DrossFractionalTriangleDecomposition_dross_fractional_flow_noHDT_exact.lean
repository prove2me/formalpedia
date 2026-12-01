-- Prove2me | Theorems.hex_b1.hex_94.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_fractional_flow_noHDT_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_noHDT_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:31:24.563158+00:00
-- url     : https://prove2.me/theorems/b1949b59-a6ff-5414-8c18-4fdc40cb0972
-- title:
--   Dross Fractional Triangle Decomposition: dross fractional flow no HDT exact
-- statement:
--   Exact Dross decomposition when no triangle has all three vertices of
--   degree at least `minDegree + 2`.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/NoHeavyTriangle.lean#L30-L102
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/NoHeavyTriangle.lean#L30-L102

module
public import Definitions.hex_2e.hex_7a.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_EdgeCountBound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Definitions.hex_fe.hex_a5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_NoHeavyTriangle
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_noHDT_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree)
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False) :
    FractionalTriangleDecomp G := by sorry
