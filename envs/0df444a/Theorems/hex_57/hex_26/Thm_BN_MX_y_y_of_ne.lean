-- Prove2me | Theorems.hex_57.hex_26.Thm_BN_MX_y_y_of_ne
-- name    : BN.MX_y_y_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:38:39.113301+00:00
-- url     : https://prove2.me/theorems/57266884-d3bd-5116-a80a-0b627a982b81
-- title:
--   BN: MX y y of ne
-- statement:
--   The BN construction uses the MX y y of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L549-L560
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L549-L560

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

theorem BN.MX_y_y_of_ne (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) {j ℓ : Fin p}
    (hjl : j ≠ ℓ) :
    M (Xconfig s t ρ x) (idxY j) (idxY ℓ) =
      ρ j * ρ ℓ * (1 + x j * x ℓ) ^ 2 := by sorry
