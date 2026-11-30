-- Prove2me | Theorems.hex_b6.hex_6c.Thm_BN_exists_sum_vecMulVec_card_le
-- name    : BN.exists_sum_vecMulVec_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:39.194041+00:00
-- url     : https://prove2.me/theorems/b66c43d4-6d35-58ed-b2bc-6436d335e90a
-- title:
--   BN: exists sum vec Mul Vec card le
-- statement:
--   Drop linearly dependent rank-one summands until at most `card n * card n` remain.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L91-L166
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L91-L166

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

theorem BN.exists_sum_vecMulVec_card_le (q : ℕ) (p : Fin q → n → ℝ) (hp : ∀ a i, 0 ≤ p a i) :
    ∃ q' ≤ Fintype.card n * Fintype.card n, ∃ p' : Fin q' → n → ℝ,
      (∀ a i, 0 ≤ p' a i) ∧
      ∑ a, vecMulVec (p a) (p a) = ∑ a, vecMulVec (p' a) (p' a) := by sorry
