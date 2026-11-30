-- Prove2me | Theorems.hex_66.hex_6b.Thm_BN_z0_dot_zVec
-- name    : BN.z0_dot_zVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:45:51.164189+00:00
-- url     : https://prove2.me/theorems/666ba48d-8712-5d6c-be25-27d68f3702de
-- title:
--   BN: z0 dot z Vec
-- statement:
--   The BN construction uses the z0 dot z Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L187-L189
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L187-L189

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

theorem BN.z0_dot_zVec (s t : Fin k → ℝ) (i : Fin k) :
    z0 ⬝ᵥ zVec s t i = -Real.sqrt (s i) := by sorry
