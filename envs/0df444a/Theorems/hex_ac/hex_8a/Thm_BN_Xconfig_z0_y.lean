-- Prove2me | Theorems.hex_ac.hex_8a.Thm_BN_Xconfig_z0_y
-- name    : BN.Xconfig_z0_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:06.293963+00:00
-- url     : https://prove2.me/theorems/ac8a87ba-3c4a-5546-9a81-a5c59f9f9a4d
-- title:
--   BN: Xconfig z0 y
-- statement:
--   The BN construction uses the Xconfig z0 y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L215-L217
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L215-L217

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

theorem BN.Xconfig_z0_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin p) :
    Xconfig s t ρ x idxZ0 (idxY j) = Real.sqrt (ρ j) * x j := by sorry
