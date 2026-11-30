-- Prove2me | Theorems.hex_75.hex_76.Thm_P2M_BN___transpose_430b6dd7e0bf
-- name    : P2M_BN___transpose_430b6dd7e0bf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:14.605817+00:00
-- url     : https://prove2.me/theorems/7576bf5f-73f2-449e-bbf2-f47342b7f715
-- title:
--   P2 M BN   transpose 430b6dd7e0bf: P2 M BN   transpose 430b6dd7e0bf
-- statement:
--   `𝒜` is real symmetric.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L45-L48
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L45-L48

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___transpose_430b6dd7e0bf (hq : ∀ i, 0 < q i) : (𝒜 t q)ᵀ = 𝒜 t q := by sorry

alias «BN».«𝒜_transpose» := P2M_BN___transpose_430b6dd7e0bf
