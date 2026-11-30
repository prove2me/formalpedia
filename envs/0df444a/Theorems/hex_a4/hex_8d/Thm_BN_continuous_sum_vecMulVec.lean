-- Prove2me | Theorems.hex_a4.hex_8d.Thm_BN_continuous_sum_vecMulVec
-- name    : BN.continuous_sum_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:53:10.215853+00:00
-- url     : https://prove2.me/theorems/a48dab70-5463-5e90-8625-7aae3c11ac53
-- title:
--   BN: continuous sum vec Mul Vec
-- statement:
--   The BN construction uses the continuous sum vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L212-L214
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L212-L214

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

theorem BN.continuous_sum_vecMulVec {q : ℕ} :
    Continuous fun p : Fin q → n → ℝ ↦ ∑ a, vecMulVec (p a) (p a) := by sorry
