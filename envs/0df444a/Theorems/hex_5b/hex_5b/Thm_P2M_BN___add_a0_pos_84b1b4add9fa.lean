-- Prove2me | Theorems.hex_5b.hex_5b.Thm_P2M_BN___add_a0_pos_84b1b4add9fa
-- name    : P2M_BN___add_a0_pos_84b1b4add9fa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:54.809549+00:00
-- url     : https://prove2.me/theorems/5b5b0bdd-9e19-5c40-b366-6afa65d2234f
-- title:
--   P2 M BN   add a0 pos 84b1b4add9fa: P2 M BN   add a0 pos 84b1b4add9fa
-- statement:
--   The P2 M BN   add a0 pos 84b1b4add9fa construction uses the P2 M BN   add a0 pos 84b1b4add9fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L31-L32
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L31-L32

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___add_a0_pos_84b1b4add9fa (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) : 0 < γ + a0 t q := by sorry

alias «BN».«γ_add_a0_pos» := P2M_BN___add_a0_pos_84b1b4add9fa
