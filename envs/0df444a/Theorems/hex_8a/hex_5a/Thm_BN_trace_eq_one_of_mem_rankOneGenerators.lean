-- Prove2me | Theorems.hex_8a.hex_5a.Thm_BN_trace_eq_one_of_mem_rankOneGenerators
-- name    : BN.trace_eq_one_of_mem_rankOneGenerators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:42.540151+00:00
-- url     : https://prove2.me/theorems/8a5a6f44-cbb4-55bb-afd2-8e74ee0f1d52
-- title:
--   BN: trace eq one of mem rank One Generators
-- statement:
--   The BN construction uses the trace eq one of mem rank One Generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L72-L75
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L72-L75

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

theorem BN.trace_eq_one_of_mem_rankOneGenerators {C : Matrix n n ℝ}
    (hC : C ∈ rankOneGenerators) : C.trace = 1 := by sorry
