-- Prove2me | Theorems.hex_b2.hex_83.Thm_P2M_BN__Mat_zero_zero_59c9bec14ab5
-- name    : P2M_BN__Mat_zero_zero_59c9bec14ab5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:43:45.457053+00:00
-- url     : https://prove2.me/theorems/b283114c-06fd-566a-9745-c56584f53e2b
-- title:
--   P2 M BN  Mat zero zero 59c9bec14ab5: P2 M BN  Mat zero zero 59c9bec14ab5
-- statement:
--   The P2 M BN  Mat zero zero 59c9bec14ab5 construction uses the P2 M BN  Mat zero zero 59c9bec14ab5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L177-L181
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L177-L181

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

theorem P2M_BN__Mat_zero_zero_59c9bec14ab5 (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 0 0 = a0 t q * (γ + a0 t q) / γ := by sorry

alias «BN».«𝒦Mat_zero_zero» := P2M_BN__Mat_zero_zero_59c9bec14ab5
