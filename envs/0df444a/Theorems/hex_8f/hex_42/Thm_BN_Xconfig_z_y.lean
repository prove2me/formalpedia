-- Prove2me | Theorems.hex_8f.hex_42.Thm_BN_Xconfig_z_y
-- name    : BN.Xconfig_z_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:35.919694+00:00
-- url     : https://prove2.me/theorems/8f42cbb0-4e45-5207-ab29-d8ff901859c5
-- title:
--   BN: Xconfig z y
-- statement:
--   The BN construction uses the Xconfig z y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L224-L227
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L224-L227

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

theorem BN.Xconfig_z_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) (j : Fin p) :
    Xconfig s t ρ x (idxZ i) (idxY j) =
      Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) := by sorry
