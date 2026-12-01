-- Prove2me | Theorems.hex_ad.hex_6e.Thm_LeanPool_DrossFractionalTriangleDecomposition_value_eq_source_sum
-- name    : LeanPool.DrossFractionalTriangleDecomposition.value_eq_source_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:39.898166+00:00
-- url     : https://prove2.me/theorems/ad6ed87e-2220-500c-863f-eac19aa69897
-- title:
--   Dross Fractional Triangle Decomposition: value eq source sum
-- statement:
--   The flow value is the sum of the source-to-edge flows.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L133-L146
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L133-L146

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

theorem LeanPool.DrossFractionalTriangleDecomposition.value_eq_source_sum (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) :
    F.value = ∑ e : Sym2 V, F.f Ghat.src (Ghat.edge e) := by sorry
