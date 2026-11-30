-- Prove2me | Theorems.hex_8c.hex_fe.Thm_BN_mulVec_fin3
-- name    : BN.mulVec_fin3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:59.290151+00:00
-- url     : https://prove2.me/theorems/8cfeb8f4-9729-51f6-b330-38877799a47e
-- title:
--   BN: mul Vec fin3
-- statement:
--   The BN construction uses the mul Vec fin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L30-L32
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L30-L32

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

theorem BN.mulVec_fin3 (M : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    (M *ᵥ z) i = M i 0 * z 0 + M i 1 * z 1 + M i 2 * z 2 := by sorry
