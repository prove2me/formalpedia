-- Prove2me | Theorems.hex_8b.hex_10.Thm_P2M_BN_dotProduct___eq_inv___aa301d51e472
-- name    : P2M_BN_dotProduct___eq_inv___aa301d51e472
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:22:19.374695+00:00
-- url     : https://prove2.me/theorems/8b10b7aa-4bc0-57df-b59d-f5cabfd95f4e
-- title:
--   P2 M BN dot Product   eq inv   aa301d51e472: P2 M BN dot Product   eq inv   aa301d51e472
-- statement:
--   The P2 M BN dot Product   eq inv   aa301d51e472 construction uses the P2 M BN dot Product   eq inv   aa301d51e472 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L338-L346
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L338-L346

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

theorem P2M_BN_dotProduct___eq_inv___aa301d51e472 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ)
    (z w : Fin 3 → ℝ) :
    z ⬝ᵥ 𝒦 t q γ *ᵥ w =
      z ⬝ᵥ (𝒜 t q)⁻¹ *ᵥ w - z 0 * w 0 / (γ + a0 t q) := by sorry

alias «BN».«dotProduct_𝒦_eq_inv_𝒜» := P2M_BN_dotProduct___eq_inv___aa301d51e472
