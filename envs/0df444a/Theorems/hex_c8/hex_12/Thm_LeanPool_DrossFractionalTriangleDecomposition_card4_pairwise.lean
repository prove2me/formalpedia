-- Prove2me | Theorems.hex_c8.hex_12.Thm_LeanPool_DrossFractionalTriangleDecomposition_card4_pairwise
-- name    : LeanPool.DrossFractionalTriangleDecomposition.card4_pairwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:15.767264+00:00
-- url     : https://prove2.me/theorems/c812f6a4-3969-5990-97c6-e770458ad75e
-- title:
--   Dross Fractional Triangle Decomposition: card4 pairwise
-- statement:
--   The four vertices of a four-element set are pairwise distinct.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L28-L54
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L28-L54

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

theorem LeanPool.DrossFractionalTriangleDecomposition.card4_pairwise {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by sorry
