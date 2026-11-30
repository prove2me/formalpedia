-- Prove2me | Theorems.hex_be.hex_81.Thm_BN_configLEE_mulVec_w
-- name    : BN.configLEE_mulVec_w
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:44:51.345219+00:00
-- url     : https://prove2.me/theorems/be8120d2-f0c1-484b-a46b-32267403ce60
-- title:
--   BN: config LEE mul Vec w
-- statement:
--   The BN construction uses the config LEE mul Vec w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L897-L912
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L897-L912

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

theorem BN.configLEE_mulVec_w (_hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) :
    configLEE s t ρ x *ᵥ configW t ρ x =
      fun a => if a = none then configγ s t ρ x else 0 := by sorry
