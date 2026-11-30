-- Prove2me | Theorems.hex_5a.hex_14.Thm_P2M_BN__Mat_zero_one_b0fb2291dce9
-- name    : P2M_BN__Mat_zero_one_b0fb2291dce9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:21:13.039209+00:00
-- url     : https://prove2.me/theorems/5a147f52-f86e-5a94-93ac-02c1a1213022
-- title:
--   P2 M BN  Mat zero one b0fb2291dce9: P2 M BN  Mat zero one b0fb2291dce9
-- statement:
--   The P2 M BN  Mat zero one b0fb2291dce9 construction uses the P2 M BN  Mat zero one b0fb2291dce9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L191-L197
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L191-L197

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

theorem P2M_BN__Mat_zero_one_b0fb2291dce9 (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 0 1 = -Real.sqrt 2 * m t q 1 * (γ + a0 t q) / γ := by sorry

alias «BN».«𝒦Mat_zero_one» := P2M_BN__Mat_zero_one_b0fb2291dce9
