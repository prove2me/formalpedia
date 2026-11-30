-- Prove2me | Theorems.hex_a6.hex_66.Thm_BN_unrestrictedSquare_det_nonneg_chamber
-- name    : BN.unrestrictedSquare_det_nonneg_chamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:19.354876+00:00
-- url     : https://prove2.me/theorems/a6662ca1-344a-55fa-a50e-af7641f8210b
-- title:
--   BN: unrestricted Square det nonneg chamber
-- statement:
--   Unrestricted dets in the chamber `a last ≤ t 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L274-L290
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L274-L290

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

theorem BN.unrestrictedSquare_det_nonneg_chamber {n : ℕ} {a t : Fin n → ℝ}
    (ha : Monotone a) (ht : Monotone t)
    (hch : n = 0 ∨ ∃ _ : NeZero n, a (finLast n) ≤ t 0) :
    0 ≤ (unrestrictedSquare a t).det := by sorry
