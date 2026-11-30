-- Prove2me | Theorems.hex_c1.hex_e4.Thm_BN_gridSupport_mul_delta_tendsto
-- name    : BN.gridSupport_mul_delta_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:23.048221+00:00
-- url     : https://prove2.me/theorems/c1e41123-130d-49e3-975f-0fb3da5b74a7
-- title:
--   BN: grid Support mul delta tendsto
-- statement:
--   The BN construction uses the grid Support mul delta tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1474-L1494
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L1474-L1494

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

theorem BN.gridSupport_mul_delta_tendsto {r c : ℕ} (hr : 0 < r)
    (a : Fin r → ℝ) (t : Fin c → ℝ) (i : Fin r) (j : Fin c) :
    Tendsto
      (fun n : ℕ =>
        (gridSupport hr a t (n + 1) i j).card * gridDelta hr a t (n + 1))
      atTop (nhds (max (t j - a i) 0)) := by sorry
