-- Prove2me | Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat
-- name    : LeanPool.DrossFractionalTriangleDecomposition.sum_Ghat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:33.063597+00:00
-- url     : https://prove2.me/theorems/ccf5703d-10dd-5f66-b651-7048908ad819
-- title:
--   Dross Fractional Triangle Decomposition: sum Ghat
-- statement:
--   A sum over network nodes splits into source, sink, and edge nodes.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L115-L123
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L115-L123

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

theorem LeanPool.DrossFractionalTriangleDecomposition.sum_Ghat (f : Ghat V → ℝ) :
    ∑ v, f v = f Ghat.src + f Ghat.snk + ∑ e : Sym2 V, f (Ghat.edge e) := by sorry
