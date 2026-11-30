-- Prove2me | Theorems.hex_99.hex_b8.Thm_BN_z0_dot_yVec
-- name    : BN.z0_dot_yVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:20.118024+00:00
-- url     : https://prove2.me/theorems/99b8c8cb-54e0-58bd-8c00-6cdc1db1f468
-- title:
--   BN: z0 dot y Vec
-- statement:
--   The BN construction uses the z0 dot y Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L191-L193
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L191-L193

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem BN.z0_dot_yVec (ρ x : Fin p → ℝ) (j : Fin p) :
    z0 ⬝ᵥ yVec ρ x j = Real.sqrt (ρ j) * x j := by sorry
