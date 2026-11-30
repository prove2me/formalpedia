-- Prove2me | Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg
-- name    : BN.configH_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:17.452416+00:00
-- url     : https://prove2.me/theorems/acdee056-0a40-538d-843c-5476c387ae0b
-- title:
--   BN: config H nonneg
-- statement:
--   The BN construction uses the config H nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L243-L246
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L243-L246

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

theorem BN.configH_nonneg (t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) (i : Fin k) : 0 ≤ configH t ρ x i := by sorry
