-- Prove2me | Theorems.hex_86.hex_22.Thm_BN_U_zero
-- name    : BN.U_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:27:42.192136+00:00
-- url     : https://prove2.me/theorems/862268ba-e69c-55e3-88bb-c9aed98ab784
-- title:
--   BN: U zero
-- statement:
--   The BN construction uses the U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L384-L388
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L384-L388

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.U_zero (γ x : ℝ) (hγ : 0 < γ) :
    U t q γ x 0 = Z t q γ x / γ := by sorry
