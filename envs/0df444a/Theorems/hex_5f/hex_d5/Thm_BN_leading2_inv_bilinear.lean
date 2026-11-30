-- Prove2me | Theorems.hex_5f.hex_d5.Thm_BN_leading2_inv_bilinear
-- name    : BN.leading2_inv_bilinear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:23.933021+00:00
-- url     : https://prove2.me/theorems/5fd5761c-b46c-4b58-9c74-4722462edc71
-- title:
--   BN: leading2 inv bilinear
-- statement:
--   The BN construction uses the leading2 inv bilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L263-L292
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L263-L292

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

theorem BN.leading2_inv_bilinear (hq : ∀ i, 0 < q i) (z0 z1 w0 w1 : ℝ) :
    z0 * w0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 0 +
      z0 * w1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 0 1 +
      z1 * w0 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 +
      z1 * w1 * ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 =
      (a0 t q * z1 + Real.sqrt 2 * m t q 1 * z0) *
          (a0 t q * w1 + Real.sqrt 2 * m t q 1 * w0) / (a0 t q * D2 t q) +
        z0 * w0 / a0 t q := by sorry
