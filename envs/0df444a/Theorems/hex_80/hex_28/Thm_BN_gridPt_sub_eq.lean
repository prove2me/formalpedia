-- Prove2me | Theorems.hex_80.hex_28.Thm_BN_gridPt_sub_eq
-- name    : BN.gridPt_sub_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:58.809529+00:00
-- url     : https://prove2.me/theorems/80288786-1aa7-460a-85b6-204d633467dc
-- title:
--   BN: grid Pt sub eq
-- statement:
--   The BN construction uses the grid Pt sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1281-L1291
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1281-L1291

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

theorem BN.gridPt_sub_eq {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    (N : ℕ) {k ℓ : Fin (N + 1)} (hkl : k ≤ ℓ) :
    gridPt hr a t N ℓ - gridPt hr a t N k =
      ((ℓ.val - k.val : ℕ) : ℝ) * gridDelta hr a t N := by sorry
