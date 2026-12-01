-- Prove2me | Theorems.hex_6f.hex_42.Thm_LeanPool_DrossFractionalTriangleDecomposition_deficient_finish_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.deficient_finish_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:28:22.167499+00:00
-- url     : https://prove2.me/theorems/6f423b7f-2060-59d6-b988-1912b8ceed2f
-- title:
--   Dross Fractional Triangle Decomposition: deficient finish exact
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the deficient finish exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DeficientCutExact.lean#L26-L170
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DeficientCutExact.lean#L26-L170

module
public import Definitions.hex_60.hex_f5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactScalar
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_e1.hex_8d.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DeficientCutExact
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset

theorem LeanPool.DrossFractionalTriangleDecomposition.deficient_finish_exact {α : Type*} (A B : Finset α)
    (hA : A.Nonempty) (hB : B.Nonempty) (T : α → ℝ) (n m cc wΔ δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hn : 20 ≤ n) (hcc : 0 < cc)
    (hccrel : 2 * wΔ = cc * (3 * n * (1 - δ) - 3))
    (hcard : (A.card : ℝ) + (B.card : ℝ) = m)
    (hTA : ∀ e ∈ A, (1 - 2 * δ) * n ≤ T e ∧ T e ≤ n)
    (hTB : ∀ e ∈ B, (1 - 2 * δ) * n ≤ T e ∧ T e ≤ n)
    (mbound : 2 * m ≤ (1 - δ + 2 * δ ^ 2) * n ^ 2 + 4 + n - 6 * δ * n)
    (ineq1 : cc * (∑ e ∈ A, (T e * (T e - δ * n) / 2 - A.card)) < ∑ e ∈ A, (T e * wΔ - 1))
    (ineq2 : cc * (∑ e ∈ B, (T e * (T e - δ * n) / 2 - B.card)) < ∑ e ∈ B, (1 - T e * wΔ)) :
    False := by sorry
