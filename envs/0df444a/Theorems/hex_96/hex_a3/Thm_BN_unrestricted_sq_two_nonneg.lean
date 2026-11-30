-- Prove2me | Theorems.hex_96.hex_a3.Thm_BN_unrestricted_sq_two_nonneg
-- name    : BN.unrestricted_sq_two_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:02:11.058789+00:00
-- url     : https://prove2.me/theorems/96a3138b-7ed9-4eeb-8194-82727c1706d6
-- title:
--   BN: unrestricted sq two nonneg
-- statement:
--   TN07. In the unrestricted chamber `a ≤ b ≤ t ≤ u`, the 2×2 minor is
--   nonnegative. The remaining factor `(t-a)(u-b)+(u-a)(t-b)` is a sum of
--   nonnegative terms in this chamber.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L129-L136
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L129-L136

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}

theorem BN.unrestricted_sq_two_nonneg {a b t u : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) (htu : t ≤ u) :
    0 ≤ (t - a) ^ 2 * (u - b) ^ 2 - (u - a) ^ 2 * (t - b) ^ 2 := by sorry
