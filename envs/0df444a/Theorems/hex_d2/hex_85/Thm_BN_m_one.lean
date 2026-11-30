-- Prove2me | Theorems.hex_d2.hex_85.Thm_BN_m_one
-- name    : BN.m_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:12.526924+00:00
-- url     : https://prove2.me/theorems/d28569f2-b5ad-5e32-bd5e-33159e429038
-- title:
--   BN: m one
-- statement:
--   The BN construction uses the m one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L93-L94
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L93-L94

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

theorem BN.m_one : m t q 1 = ∑ i, q i * t i := by sorry
