-- Prove2me | Theorems.hex_4e.hex_eb.Thm_BN_Vvec_eq_e0_add_sum
-- name    : BN.Vvec_eq_e0_add_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:17:59.744061+00:00
-- url     : https://prove2.me/theorems/4eeba9f2-e8f2-5f23-affc-30740e16f1a9
-- title:
--   BN: Vvec eq e0 add sum
-- statement:
--   The BN construction uses the Vvec eq e0 add sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1098-L1107
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1098-L1107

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

theorem BN.Vvec_eq_e0_add_sum (q : Fin k → ℝ) :
    Vvec t q = e (0 : Fin 3) + ∑ i, q i • v (t i) := by sorry
