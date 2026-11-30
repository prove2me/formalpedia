-- Prove2me | Theorems.hex_a5.hex_a3.Thm_BN_weighted_sum_offDiag
-- name    : BN.weighted_sum_offDiag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:58:32.289756+00:00
-- url     : https://prove2.me/theorems/a5a36d86-0824-5716-b687-ca6d895fc100
-- title:
--   BN: weighted sum off Diag
-- statement:
--   The BN construction uses the weighted sum off Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1534-L1557
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1534-L1557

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

theorem BN.weighted_sum_offDiag {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (ℓ : n → n → ℝ) {i j : n} (hij : i ≠ j) :
    ∑ p, ∑ q, (if p < q then ℓ p q else 0) *
        vecMulVec (e p - e q) (e p - e q) i j =
      if i < j then -ℓ i j else if j < i then -ℓ j i else 0 := by sorry
