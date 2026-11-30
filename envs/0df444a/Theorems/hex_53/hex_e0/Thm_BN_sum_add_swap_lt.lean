-- Prove2me | Theorems.hex_53.hex_e0.Thm_BN_sum_add_swap_lt
-- name    : BN.sum_add_swap_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:18.310196+00:00
-- url     : https://prove2.me/theorems/53e08024-3dd2-4909-b4e2-6572d00dec6a
-- title:
--   BN: sum add swap lt
-- statement:
--   Split a vanishing-diagonal double sum into strictly upper-triangular pairs.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L58-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean#L58-L89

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

theorem BN.sum_add_swap_lt (f : Fin k → Fin k → ℝ) (hf : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j =
      ∑ i, ∑ j ∈ univ.filter (fun j ↦ i < j), (f i j + f j i) := by sorry
