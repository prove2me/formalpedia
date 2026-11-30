-- Prove2me | Theorems.hex_8f.hex_5a.Thm_BN_Vvec_zero
-- name    : BN.Vvec_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:06.19945+00:00
-- url     : https://prove2.me/theorems/8f5a817a-ffb0-5957-a60d-12018c936d84
-- title:
--   BN: Vvec zero
-- statement:
--   `V = 𝒜 e₀`, so the `0`-coordinate is `𝒜 0 0 = a₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L38-L39
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean#L38-L39

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.Vvec_zero : Vvec t q 0 = a0 t q := by sorry
