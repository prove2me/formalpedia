-- Prove2me | Theorems.hex_7a.hex_2c.Thm_BN_M_eq_elimC0_add_C1_add_Lred
-- name    : BN.M_eq_elimC0_add_C1_add_Lred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:19:15.611964+00:00
-- url     : https://prove2.me/theorems/7a2c6558-3b12-5e1a-b99c-60d15a87bc62
-- title:
--   BN: M eq elim C0 add C1 add Lred
-- statement:
--   **SC17.** `M = elimC0 + extend C₁ + extend L_red`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2145-L2153
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2145-L2153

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

theorem BN.M_eq_elimC0_add_C1_add_Lred (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (hγ : 0 < configγ s t ρ x) :
    M (Xconfig s t ρ x) =
      elimC0 s t ρ x +
        extendByZeroT (k := k) (configC1 s t ρ x) +
          extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) := by sorry
