-- Prove2me | Theorems.hex_7f.hex_8b.Thm_BN_continuous_vecMulVec_self
-- name    : BN.continuous_vecMulVec_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:27.807635+00:00
-- url     : https://prove2.me/theorems/7f8b6f20-347b-586f-88f6-3958ef0e1905
-- title:
--   BN: continuous vec Mul Vec self
-- statement:
--   The BN construction uses the continuous vec Mul Vec self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L43-L45
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L43-L45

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

theorem BN.continuous_vecMulVec_self :
    Continuous fun p : n → ℝ ↦ vecMulVec p p := by sorry
