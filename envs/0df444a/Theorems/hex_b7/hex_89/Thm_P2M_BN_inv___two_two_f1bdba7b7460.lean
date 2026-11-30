-- Prove2me | Theorems.hex_b7.hex_89.Thm_P2M_BN_inv___two_two_f1bdba7b7460
-- name    : P2M_BN_inv___two_two_f1bdba7b7460
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:28.62426+00:00
-- url     : https://prove2.me/theorems/b78983fb-4e91-5497-81a5-ea0a099f4d35
-- title:
--   P2 M BN inv   two two f1bdba7b7460: P2 M BN inv   two two f1bdba7b7460
-- statement:
--   The P2 M BN inv   two two f1bdba7b7460 construction uses the P2 M BN inv   two two f1bdba7b7460 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L59-L71
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L59-L71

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

theorem P2M_BN_inv___two_two_f1bdba7b7460 (hq : ∀ i, 0 < q i) :
    (𝒜 t q)⁻¹ 2 2 = D2 t q / Δ t q := by sorry

alias «BN».«inv_𝒜_two_two» := P2M_BN_inv___two_two_f1bdba7b7460
