-- Prove2me | Theorems.hex_61.hex_9f.Thm_BN_truncated_sq_two_nonneg
-- name    : BN.truncated_sq_two_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:16.300499+00:00
-- url     : https://prove2.me/theorems/619f1e51-3337-5164-8bee-797e323f5fa1
-- title:
--   BN: truncated sq two nonneg
-- statement:
--   TN09. Two-by-two minor of truncated squares.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L167-L192
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L167-L192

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

theorem BN.truncated_sq_two_nonneg {a b t u : ℝ} (hab : a ≤ b) (htu : t ≤ u) :
    0 ≤ (max (t - a) 0) ^ 2 * (max (u - b) 0) ^ 2 -
      (max (u - a) 0) ^ 2 * (max (t - b) 0) ^ 2 := by sorry
