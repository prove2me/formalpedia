-- Prove2me | Theorems.hex_a5.hex_59.Thm_P2M_BN_N_eq___inv_U_9d81effb1d6c
-- name    : P2M_BN_N_eq___inv_U_9d81effb1d6c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:27:24.143442+00:00
-- url     : https://prove2.me/theorems/a559e8b9-c38c-598e-8bd7-3ba68fada53b
-- title:
--   P2 M BN N eq   inv U 9d81effb1d6c: P2 M BN N eq   inv U 9d81effb1d6c
-- statement:
--   The P2 M BN N eq   inv U 9d81effb1d6c construction uses the P2 M BN N eq   inv U 9d81effb1d6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L378-L382
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L378-L382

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

theorem P2M_BN_N_eq___inv_U_9d81effb1d6c (γ : ℝ) (hq : ∀ i, 0 < q i) (x : ℝ) :
    N t q x = Δ t q * ((𝒜 t q)⁻¹ *ᵥ U t q γ x) 2 := by sorry

alias «BN».«N_eq_Δ_inv_U» := P2M_BN_N_eq___inv_U_9d81effb1d6c
