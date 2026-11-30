-- Prove2me | Theorems.hex_97.hex_79.Thm_P2M_BN__Mat01_inv_one_one_2ccef0001dd2
-- name    : P2M_BN__Mat01_inv_one_one_2ccef0001dd2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:21:21.187483+00:00
-- url     : https://prove2.me/theorems/977954b9-5906-51bb-847e-ff4c4c22315a
-- title:
--   P2 M BN  Mat01 inv one one 2ccef0001dd2: P2 M BN  Mat01 inv one one 2ccef0001dd2
-- statement:
--   The P2 M BN  Mat01 inv one one 2ccef0001dd2 construction uses the P2 M BN  Mat01 inv one one 2ccef0001dd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L221-L228
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L221-L228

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

theorem P2M_BN__Mat01_inv_one_one_2ccef0001dd2 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 = a0 t q / D2 t q := by sorry

alias «BN».«𝒦Mat01_inv_one_one» := P2M_BN__Mat01_inv_one_one_2ccef0001dd2
