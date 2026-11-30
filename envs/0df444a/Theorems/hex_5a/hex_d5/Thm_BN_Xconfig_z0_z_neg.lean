-- Prove2me | Theorems.hex_5a.hex_d5.Thm_BN_Xconfig_z0_z_neg
-- name    : BN.Xconfig_z0_z_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:13.269056+00:00
-- url     : https://prove2.me/theorems/5ad5828e-96ca-5eb3-ae52-30b45d04597e
-- title:
--   BN: Xconfig z0 z neg
-- statement:
--   The BN construction uses the Xconfig z0 z neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L317-L320
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L317-L320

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
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.Xconfig_z0_z_neg (hs : ∀ i, 0 < s i) (i : Fin k) :
    Xconfig s t ρ x idxZ0 (idxZ i) < 0 := by sorry
