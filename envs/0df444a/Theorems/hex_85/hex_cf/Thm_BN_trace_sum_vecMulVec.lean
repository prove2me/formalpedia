-- Prove2me | Theorems.hex_85.hex_cf.Thm_BN_trace_sum_vecMulVec
-- name    : BN.trace_sum_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:18.828157+00:00
-- url     : https://prove2.me/theorems/85cff591-0928-52c5-bcba-140ce50df2c7
-- title:
--   BN: trace sum vec Mul Vec
-- statement:
--   The BN construction uses the trace sum vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L86-L88
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L86-L88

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

theorem BN.trace_sum_vecMulVec {q : ℕ} (p : Fin q → n → ℝ) :
    (∑ a, vecMulVec (p a) (p a)).trace = ∑ a, ∑ i, p a i ^ 2 := by sorry
