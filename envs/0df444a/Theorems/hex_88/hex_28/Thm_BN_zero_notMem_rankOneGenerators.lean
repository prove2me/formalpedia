-- Prove2me | Theorems.hex_88.hex_28.Thm_BN_zero_notMem_rankOneGenerators
-- name    : BN.zero_notMem_rankOneGenerators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:27.163471+00:00
-- url     : https://prove2.me/theorems/8828bf2e-e63c-4b88-b8db-ea90133e2d0d
-- title:
--   BN: zero not Mem rank One Generators
-- statement:
--   CP06: the unit-mass rank-one generators do not contain the zero matrix.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L78-L81
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L78-L81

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

theorem BN.zero_notMem_rankOneGenerators : (0 : Matrix n n ℝ) ∉ rankOneGenerators := by sorry
