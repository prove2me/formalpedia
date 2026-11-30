-- Prove2me | Theorems.hex_d1.hex_84.Thm_BN_gridSupport_card_mul_delta_sub_le
-- name    : BN.gridSupport_card_mul_delta_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:46.851532+00:00
-- url     : https://prove2.me/theorems/d184a8bc-1760-59d1-8151-b76e4fb7b6e8
-- title:
--   BN: grid Support card mul delta sub le
-- statement:
--   The BN construction uses the grid Support card mul delta sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1315-L1467
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1315-L1467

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
open Finset Filter Metric
noncomputable section

theorem BN.gridSupport_card_mul_delta_sub_le {r c : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (t : Fin c → ℝ) {N : ℕ} (hN : 0 < N)
    (i : Fin r) (j : Fin c) :
    |((gridSupport hr a t N i j).card : ℝ) * gridDelta hr a t N -
        max (t j - a i) 0| ≤ 2 * gridDelta hr a t N := by sorry
