-- Prove2me | Theorems.hex_6a.hex_af.Thm_BN_configLred_of_ne
-- name    : BN.configLred_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:19:53.62226+00:00
-- url     : https://prove2.me/theorems/6aaf38e0-1764-5d1b-b7a4-aee43d829bcd
-- title:
--   BN: config Lred of ne
-- statement:
--   The BN construction uses the config Lred of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1359-L1453
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1359-L1453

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

theorem BN.configLred_of_ne (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) {j ℓ : Fin p} (hjl : j ≠ ℓ) :
    -(configLred s t ρ x hs hρ hγ j ℓ) =
      ρ j * ρ ℓ *
        (∑ i, configQ s t ρ x i * truncSq (t i) (x j) * truncSq (t i) (x ℓ) +
          h t (configQ s t ρ x) (x j) * h t (configQ s t ρ x) (x ℓ) /
            configγ s t ρ x) := by sorry
