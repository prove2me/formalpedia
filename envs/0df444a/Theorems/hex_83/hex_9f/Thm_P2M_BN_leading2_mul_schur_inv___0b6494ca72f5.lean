-- Prove2me | Theorems.hex_83.hex_9f.Thm_P2M_BN_leading2_mul_schur_inv___0b6494ca72f5
-- name    : P2M_BN_leading2_mul_schur_inv___0b6494ca72f5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:10.992903+00:00
-- url     : https://prove2.me/theorems/839fe38e-f137-5c5f-abd7-7c19b5bb582a
-- title:
--   P2 M BN leading2 mul schur inv   0b6494ca72f5: P2 M BN leading2 mul schur inv   0b6494ca72f5
-- statement:
--   The `{0,1}` Schur complement of `𝒜⁻¹` is `(𝒜[{0,1}])⁻¹`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L111-L163
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L111-L163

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

theorem P2M_BN_leading2_mul_schur_inv___0b6494ca72f5 (hq : ∀ i, 0 < q i) :
    (𝒜 t q).submatrix Fin.castSucc Fin.castSucc *
        Matrix.of (fun i j : Fin 2 ↦
          (𝒜 t q)⁻¹ i.castSucc j.castSucc -
            (𝒜 t q)⁻¹ i.castSucc 2 * (𝒜 t q)⁻¹ 2 j.castSucc /
              (𝒜 t q)⁻¹ 2 2) =
      1 := by sorry

alias «BN».«leading2_mul_schur_inv_𝒜» := P2M_BN_leading2_mul_schur_inv___0b6494ca72f5
