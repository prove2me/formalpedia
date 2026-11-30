-- Prove2me | Theorems.hex_ad.hex_6a.Thm_BN_unrestrictedSquare_det_two
-- name    : BN.unrestrictedSquare_det_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:28.402774+00:00
-- url     : https://prove2.me/theorems/ad6a3a6c-b0b3-5b3e-b0ff-b30bd4be8a34
-- title:
--   BN: unrestricted Square det two
-- statement:
--   The BN construction uses the unrestricted Square det two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L138-L142
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L138-L142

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

theorem BN.unrestrictedSquare_det_two {a t : Fin 2 → ℝ}
    (ha : a 0 ≤ a 1) (ht : t 0 ≤ t 1) (hbt : a 1 ≤ t 0) :
    0 ≤ (unrestrictedSquare a t).det := by sorry
