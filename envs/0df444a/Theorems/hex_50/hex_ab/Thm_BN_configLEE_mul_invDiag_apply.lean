-- Prove2me | Theorems.hex_50.hex_ab.Thm_BN_configLEE_mul_invDiag_apply
-- name    : BN.configLEE_mul_invDiag_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:44:37.917649+00:00
-- url     : https://prove2.me/theorems/50abbe34-2876-534c-b2f4-f6eff880f222
-- title:
--   BN: config LEE mul inv Diag apply
-- statement:
--   The BN construction uses the config LEE mul inv Diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L920-L939
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L920-L939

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

theorem BN.configLEE_mul_invDiag_apply (a b : Option (Fin k)) :
    (configLEE s t ρ x * configLEE_invDiag s t ρ x) a b =
      match b with
      | none => 0
      | some j => configLEE s t ρ x a (some j) * (s j * configD t ρ x j)⁻¹ := by sorry
