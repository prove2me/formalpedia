-- Prove2me | Theorems.hex_b0.hex_41.Thm_BN_isCompletelyPositive_zero
-- name    : BN.isCompletelyPositive_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:17.424178+00:00
-- url     : https://prove2.me/theorems/b041c305-196f-5394-9bb4-9f3ef93873c5
-- title:
--   BN: is Completely Positive zero
-- statement:
--   The BN construction uses the is Completely Positive zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L83-L84
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L83-L84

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

theorem BN.isCompletelyPositive_zero : IsCompletelyPositive (0 : Matrix n n ℝ) := by sorry
