-- Prove2me | Theorems.hex_97.hex_46.Thm_BN_unrestrictedSquare_det_fin_three
-- name    : BN.unrestrictedSquare_det_fin_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:44.472439+00:00
-- url     : https://prove2.me/theorems/97461f93-75c6-4114-b54e-51161bb64ffa
-- title:
--   BN: unrestricted Square det fin three
-- statement:
--   Closed form for the 3×3 minor of unrestricted squares.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L145-L150
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L145-L150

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

theorem BN.unrestrictedSquare_det_fin_three (a t : Fin 3 → ℝ) :
    (unrestrictedSquare a t).det =
      2 * (a 1 - a 0) * (a 2 - a 1) * (a 2 - a 0) *
        (t 1 - t 0) * (t 2 - t 1) * (t 2 - t 0) := by sorry
