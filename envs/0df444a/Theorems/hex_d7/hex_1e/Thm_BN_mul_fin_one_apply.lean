-- Prove2me | Theorems.hex_d7.hex_1e.Thm_BN_mul_fin_one_apply
-- name    : BN.mul_fin_one_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:41:12.713179+00:00
-- url     : https://prove2.me/theorems/d71e0054-123d-577a-a2f5-4db238608c11
-- title:
--   BN: mul fin one apply
-- statement:
--   The BN construction uses the mul fin one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L81-L94
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L81-L94

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.mul_fin_one_apply (C : Matrix (Fin 1) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin 1) ℝ) :
    (C * M * B) 0 0 = (fun i ↦ C 0 i) ⬝ᵥ (M *ᵥ fun i ↦ B i 0) := by sorry
