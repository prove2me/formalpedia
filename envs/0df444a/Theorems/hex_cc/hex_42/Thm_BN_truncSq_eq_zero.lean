-- Prove2me | Theorems.hex_cc.hex_42.Thm_BN_truncSq_eq_zero
-- name    : BN.truncSq_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:29.188878+00:00
-- url     : https://prove2.me/theorems/cc4252d2-db29-555d-9274-490608e33059
-- title:
--   BN: trunc Sq eq zero
-- statement:
--   The BN construction uses the trunc Sq eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L37-L38
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L37-L38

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

theorem BN.truncSq_eq_zero {ti x : ℝ} (h : x ≤ ti) : truncSq ti x = 0 := by sorry
