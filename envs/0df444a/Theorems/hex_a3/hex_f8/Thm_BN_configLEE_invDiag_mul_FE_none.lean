-- Prove2me | Theorems.hex_a3.hex_f8.Thm_BN_configLEE_invDiag_mul_FE_none
-- name    : BN.configLEE_invDiag_mul_FE_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:51:23.930538+00:00
-- url     : https://prove2.me/theorems/a3f8e7e3-008e-5762-9a53-0dcf20f08d65
-- title:
--   BN: config LEE inv Diag mul FE none
-- statement:
--   The BN construction uses the config LEE inv Diag mul FE none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1130-L1135
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1130-L1135

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.configLEE_invDiag_mul_FE_none :
    (configLEE_invDiag s t ρ x * configFE s t ρ x) none = (0 : Fin 3 → ℝ) := by sorry
