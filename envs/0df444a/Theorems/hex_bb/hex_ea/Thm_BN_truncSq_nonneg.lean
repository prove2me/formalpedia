-- Prove2me | Theorems.hex_bb.hex_ea.Thm_BN_truncSq_nonneg
-- name    : BN.truncSq_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:35:43.020881+00:00
-- url     : https://prove2.me/theorems/bbeaf821-f642-4797-ae3f-f20db52631d2
-- title:
--   BN: trunc Sq nonneg
-- statement:
--   The BN construction uses the trunc Sq nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L34-L35
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L34-L35

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
set_option autoImplicit true
open BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)

theorem BN.truncSq_nonneg (ti x : ℝ) : 0 ≤ truncSq ti x := by sorry
