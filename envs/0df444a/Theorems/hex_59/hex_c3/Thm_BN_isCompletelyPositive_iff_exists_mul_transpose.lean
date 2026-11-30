-- Prove2me | Theorems.hex_59.hex_c3.Thm_BN_isCompletelyPositive_iff_exists_mul_transpose
-- name    : BN.isCompletelyPositive_iff_exists_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:33.703033+00:00
-- url     : https://prove2.me/theorems/59c3b0a4-a914-5dfe-bdc2-6aea8bfce131
-- title:
--   BN: is Completely Positive iff exists mul transpose
-- statement:
--   The BN construction uses the is Completely Positive iff exists mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L67-L76
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L67-L76

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]

theorem BN.isCompletelyPositive_iff_exists_mul_transpose {C : Matrix n n ℝ} :
    IsCompletelyPositive C ↔
      ∃ (r : ℕ) (A : Matrix n (Fin r) ℝ), (∀ i j, 0 ≤ A i j) ∧ C = A * Aᵀ := by sorry
