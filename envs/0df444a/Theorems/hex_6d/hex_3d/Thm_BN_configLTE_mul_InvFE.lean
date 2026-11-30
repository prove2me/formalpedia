-- Prove2me | Theorems.hex_6d.hex_3d.Thm_BN_configLTE_mul_InvFE
-- name    : BN.configLTE_mul_InvFE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:53:11.719151+00:00
-- url     : https://prove2.me/theorems/6d3dac34-7207-51df-a46d-af538eeceed4
-- title:
--   BN: config LTE mul Inv FE
-- statement:
--   The BN construction uses the config LTE mul Inv FE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1292-L1319
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1292-L1319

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

theorem BN.configLTE_mul_InvFE (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) (j : Fin p) :
    (configLTE s t ρ x * configInvFE s t ρ x) j =
      -ρ j •
        (∑ i, (configQ s t ρ x i * truncSq (t i) (x j)) • v (t i) +
          (h t (configQ s t ρ x) (x j) / configγ s t ρ x) •
            Vvec t (configQ s t ρ x)) := by sorry
