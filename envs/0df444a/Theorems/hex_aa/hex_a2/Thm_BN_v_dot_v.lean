-- Prove2me | Theorems.hex_aa.hex_a2.Thm_BN_v_dot_v
-- name    : BN.v_dot_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:26:27.025853+00:00
-- url     : https://prove2.me/theorems/aaa29392-1a3e-588b-b494-eb8150dab6d0
-- title:
--   BN: v dot v
-- statement:
--   The BN construction uses the v dot v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L205-L210
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L205-L210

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

theorem BN.v_dot_v (t₁ t₂ : ℝ) : v t₁ ⬝ᵥ v t₂ = (1 + t₁ * t₂) ^ 2 := by sorry
