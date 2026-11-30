-- Prove2me | Theorems.hex_8a.hex_83.Thm_P2M_BN__Mat01_inv_one_zero_67e01d030394
-- name    : P2M_BN__Mat01_inv_one_zero_67e01d030394
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:21:40.818203+00:00
-- url     : https://prove2.me/theorems/8a83c4a8-d0f8-5911-8e2b-813052c2cd31
-- title:
--   P2 M BN  Mat01 inv one zero 67e01d030394: P2 M BN  Mat01 inv one zero 67e01d030394
-- statement:
--   The P2 M BN  Mat01 inv one zero 67e01d030394 construction uses the P2 M BN  Mat01 inv one zero 67e01d030394 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L230-L238
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L230-L238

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

theorem P2M_BN__Mat01_inv_one_zero_67e01d030394 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 =
      Real.sqrt 2 * m t q 1 / D2 t q := by sorry

alias «BN».«𝒦Mat01_inv_one_zero» := P2M_BN__Mat01_inv_one_zero_67e01d030394
