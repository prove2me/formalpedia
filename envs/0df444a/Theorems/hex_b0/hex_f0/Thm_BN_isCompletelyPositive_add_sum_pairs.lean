-- Prove2me | Theorems.hex_b0.hex_f0.Thm_BN_isCompletelyPositive_add_sum_pairs
-- name    : BN.isCompletelyPositive_add_sum_pairs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:40.891638+00:00
-- url     : https://prove2.me/theorems/b0f0fdc2-e435-46c6-b8fa-9021a1e3cd75
-- title:
--   BN: is Completely Positive add sum pairs
-- statement:
--   The BN construction uses the is Completely Positive add sum pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2555-L2584
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2555-L2584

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
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [LinearOrder n]

theorem BN.isCompletelyPositive_add_sum_pairs {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (ℓ : n → n → ℝ) (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (hℓ : ∀ p ∈ s, 0 ≤ ℓ p.1 p.2) (hslack : ∀ p ∈ s, ℓ p.1 p.2 ≤ C p.1 p.2) :
    IsCompletelyPositive
      (C + ∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) := by sorry
