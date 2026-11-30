-- Prove2me | Theorems.hex_cb.hex_d2.Thm_BN_MX_z0_nonneg
-- name    : BN.MX_z0_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:29.423131+00:00
-- url     : https://prove2.me/theorems/cbd2b1ce-0cfc-57da-bb79-7a366812166c
-- title:
--   BN: MX z0 nonneg
-- statement:
--   The BN construction uses the MX z0 nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L525-L535
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L525-L535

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

theorem BN.MX_z0_nonneg (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    (α : ConfigIdx k p) :
    0 ≤ M (Xconfig s t ρ x) idxZ0 α := by sorry
