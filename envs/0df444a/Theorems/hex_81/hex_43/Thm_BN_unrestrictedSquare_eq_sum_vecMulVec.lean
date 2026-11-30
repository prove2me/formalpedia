-- Prove2me | Theorems.hex_81.hex_43.Thm_BN_unrestrictedSquare_eq_sum_vecMulVec
-- name    : BN.unrestrictedSquare_eq_sum_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:04:36.771954+00:00
-- url     : https://prove2.me/theorems/81433ac0-847a-592c-a3c1-f65379fa9842
-- title:
--   BN: unrestricted Square eq sum vec Mul Vec
-- statement:
--   TN05. The identity `(t - a)² = t² + a² - 2 t a` as a three-term
--   rank-one expansion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L71-L78
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L71-L78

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

theorem BN.unrestrictedSquare_eq_sum_vecMulVec (a : ι → ℝ) (t : κ → ℝ) :
    unrestrictedSquare a t =
      vecMulVec (fun i => a i ^ 2) (fun _ => (1 : ℝ)) +
      vecMulVec (fun _ => (1 : ℝ)) (fun j => t j ^ 2) +
      (-2 : ℝ) • vecMulVec a t := by sorry
