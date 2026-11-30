-- Prove2me | Theorems.hex_9b.hex_43.Thm_BN_configC1_eq_conj
-- name    : BN.configC1_eq_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:12:11.679804+00:00
-- url     : https://prove2.me/theorems/9b43668f-b5da-53eb-8252-c43e6b259ba3
-- title:
--   BN: config C1 eq conj
-- statement:
--   The BN construction uses the config C1 eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1927-L1959
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1927-L1959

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

theorem BN.configC1_eq_conj (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    configC1 s t ρ x =
      configU s t ρ x hs hρ hγ *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
            (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x)⁻¹ *
        (configU s t ρ x hs hρ hγ)ᵀ := by sorry
