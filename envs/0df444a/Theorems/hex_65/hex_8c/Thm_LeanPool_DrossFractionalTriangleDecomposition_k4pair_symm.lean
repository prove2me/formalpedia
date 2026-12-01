-- Prove2me | Theorems.hex_65.hex_8c.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_symm
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4pair_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:16.342151+00:00
-- url     : https://prove2.me/theorems/658c842f-6454-5299-b856-0814716218bd
-- title:
--   Dross Fractional Triangle Decomposition: k4pair symm
-- statement:
--   The rooted-K₄ pair relation is symmetric.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L72-L81
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L72-L81

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4pair_symm (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    K4pair G e₁ e₂ ↔ K4pair G e₂ e₁ := by sorry
