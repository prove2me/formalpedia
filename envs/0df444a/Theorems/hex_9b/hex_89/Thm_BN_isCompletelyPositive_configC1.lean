-- Prove2me | Theorems.hex_9b.hex_89.Thm_BN_isCompletelyPositive_configC1
-- name    : BN.isCompletelyPositive_configC1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:13:11.235767+00:00
-- url     : https://prove2.me/theorems/9b891438-3ef3-5aa0-8899-71a56c6311f8
-- title:
--   BN: is Completely Positive config C1
-- statement:
--   **SC13.** `C₁` is completely positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1979-L1988
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1979-L1988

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

theorem BN.isCompletelyPositive_configC1 (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    (hγ : 0 < configγ s t ρ x) :
    IsCompletelyPositive (configC1 s t ρ x) := by sorry
