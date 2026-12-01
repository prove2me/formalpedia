-- Prove2me | Theorems.hex_81.hex_71.Thm_DrossTriangle_dross_fractional_triangle_decomposition
-- name    : DrossTriangle.dross_fractional_triangle_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:33:27.331775+00:00
-- url     : https://prove2.me/theorems/81718986-33d9-5348-ba2c-d1c8ee39b067
-- title:
--   Dross Triangle: dross fractional triangle decomposition
-- statement:
--   **Dross (2016).** A finite graph on `n` vertices with minimum degree at least `9n/10` has a
--   fractional triangle decomposition.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/Solution.lean#L41-L46
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/Solution.lean#L41-L46

module
public import Mathlib
public import Definitions.hex_9d.hex_80.Def_LeanPool_DrossFractionalTriangleDecomposition
public import Definitions.hex_e6.hex_45.Def_DrossTriangle_Solution
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open DrossTriangle

theorem DrossTriangle.dross_fractional_triangle_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : 9 * Fintype.card V ≤ 10 * G.minDegree) :
    FractionalTriangleDecomp G := by sorry
