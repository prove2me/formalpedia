-- Prove2me | Theorems.hex_6d.hex_b5.Thm_BN_elimTT_eq_LTT_add_FT_FT
-- name    : BN.elimTT_eq_LTT_add_FT_FT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:05:17.573588+00:00
-- url     : https://prove2.me/theorems/6db5b3f0-24fc-50ae-8910-00d78ab059e1
-- title:
--   BN: elim TT eq LTT add FT FT
-- statement:
--   The BN construction uses the elim TT eq LTT add FT FT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1763-L1774
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1763-L1774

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

theorem BN.elimTT_eq_LTT_add_FT_FT (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    elimTT s t ρ x =
      configLTT s t ρ x + configFT s t ρ x * (configFT s t ρ x)ᵀ := by sorry
