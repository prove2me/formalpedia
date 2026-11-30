-- Prove2me | Theorems.hex_66.hex_d8.Thm_BN_isClosed_nonnegativeUnitSphere
-- name    : BN.isClosed_nonnegativeUnitSphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:47:38.675804+00:00
-- url     : https://prove2.me/theorems/66d868b3-6011-4b10-9256-1a91d1128582
-- title:
--   BN: is Closed nonnegative Unit Sphere
-- statement:
--   The BN construction uses the is Closed nonnegative Unit Sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L47-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Closed.lean#L47-L56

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

theorem BN.isClosed_nonnegativeUnitSphere : IsClosed (nonnegativeUnitSphere (n := n)) := by sorry
