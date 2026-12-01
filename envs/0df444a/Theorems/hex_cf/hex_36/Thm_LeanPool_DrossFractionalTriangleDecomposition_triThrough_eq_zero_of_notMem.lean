-- Prove2me | Theorems.hex_cf.hex_36.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_eq_zero_of_notMem
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triThrough_eq_zero_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:39.30848+00:00
-- url     : https://prove2.me/theorems/cf3699a3-5fda-5558-bf55-0503c513bea8
-- title:
--   Dross Fractional Triangle Decomposition: tri Through eq zero of not Mem
-- statement:
--   A nonedge lies in no graph triangle.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L126-L130
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L126-L130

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

theorem LeanPool.DrossFractionalTriangleDecomposition.triThrough_eq_zero_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∉ G.edgeFinset) : triThrough G e = 0 := by sorry
