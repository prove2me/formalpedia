-- Prove2me | Theorems.hex_8d.hex_4f.Thm_BN_truncatedSquare_eq_unrestrictedSquare
-- name    : BN.truncatedSquare_eq_unrestrictedSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:11.406138+00:00
-- url     : https://prove2.me/theorems/8d4fcb74-0912-5baa-881c-7222077dbcac
-- title:
--   BN: truncated Square eq unrestricted Square
-- statement:
--   TN11. In the unrestricted chamber every truncated entry is unrestricted.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L236-L241
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L236-L241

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

theorem BN.truncatedSquare_eq_unrestrictedSquare {k : ℕ} [NeZero k] {a t : Fin k → ℝ}
    (ha : Monotone a) (ht : Monotone t) (h : a (finLast k) ≤ t 0) :
    truncatedSquare a t = unrestrictedSquare a t := by sorry
