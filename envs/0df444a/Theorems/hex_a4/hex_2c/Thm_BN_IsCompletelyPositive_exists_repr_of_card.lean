-- Prove2me | Theorems.hex_a4.hex_2c.Thm_BN_IsCompletelyPositive_exists_repr_of_card
-- name    : BN.IsCompletelyPositive.exists_repr_of_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:52.305137+00:00
-- url     : https://prove2.me/theorems/a42cb6c8-bbc2-536b-9607-05fbca2b0590
-- title:
--   Is Completely Positive: exists repr of card
-- statement:
--   A CP matrix is a sum of at most `card n * card n` nonnegative rank-ones, padded.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L177-L210
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L177-L210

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

theorem BN.IsCompletelyPositive.exists_repr_of_card {C : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) :
    ∃ p : Fin (Fintype.card n * Fintype.card n) → n → ℝ,
      (∀ a i, 0 ≤ p a i) ∧ C = ∑ a, vecMulVec (p a) (p a) := by sorry
