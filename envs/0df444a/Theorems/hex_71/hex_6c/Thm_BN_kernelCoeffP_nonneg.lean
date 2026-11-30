-- Prove2me | Theorems.hex_71.hex_6c.Thm_BN_kernelCoeffP_nonneg
-- name    : BN.kernelCoeffP_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:40.715123+00:00
-- url     : https://prove2.me/theorems/716c7577-b118-4e2a-ab1a-1c3f0fd76e40
-- title:
--   BN: kernel Coeff P nonneg
-- statement:
--   The BN construction uses the kernel Coeff P nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L63-L65
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean#L63-L65

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.kernelCoeffP_nonneg (hq : ∀ i, 0 < q i) : 0 ≤ kernelCoeffP t q := by sorry
