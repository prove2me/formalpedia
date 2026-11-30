-- Prove2me | Theorems.hex_5a.hex_74.Thm_BN_isClosed_isCompletelyPositive
-- name    : BN.isClosed_isCompletelyPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:39:56.715643+00:00
-- url     : https://prove2.me/theorems/5a749d12-ca9f-5648-a677-144dcbd3e7d4
-- title:
--   BN: is Closed is Completely Positive
-- statement:
--   CP07: the completely positive cone is closed.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L217-L288
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L217-L288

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

theorem BN.isClosed_isCompletelyPositive :
    IsClosed {C : Matrix n n ℝ | IsCompletelyPositive C} := by sorry
