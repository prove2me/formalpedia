-- Prove2me | Theorems.hex_ba.hex_c9.Thm_P2M_BN___shermanMorrison_3dab8e7e1a44
-- name    : P2M_BN___shermanMorrison_3dab8e7e1a44
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:08.777605+00:00
-- url     : https://prove2.me/theorems/bac9fd34-37f4-59ef-8938-55cacd175d07
-- title:
--   P2 M BN   sherman Morrison 3dab8e7e1a44: P2 M BN   sherman Morrison 3dab8e7e1a44
-- statement:
--   Sherman–Morrison: `𝒦 = 𝒜⁻¹ - e₀ e₀ᵀ / (γ + a₀)`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L58-L95
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L58-L95

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___shermanMorrison_3dab8e7e1a44 (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    𝒦 t q γ =
      (𝒜 t q)⁻¹ - (1 / (γ + a0 t q)) • vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by sorry

alias «BN».«𝒦_shermanMorrison» := P2M_BN___shermanMorrison_3dab8e7e1a44
