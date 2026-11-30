-- Prove2me | Theorems.hex_9a.hex_0f.Thm_BN_mul_mul_col_apply
-- name    : BN.mul_mul_col_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:08:01.444766+00:00
-- url     : https://prove2.me/theorems/9a0f7466-b9f4-5a17-8fce-0ce874734918
-- title:
--   BN: mul mul col apply
-- statement:
--   The BN construction uses the mul mul col apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2092-L2096
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2092-L2096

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
variable {k p : ℕ}
open Finset

theorem BN.mul_mul_col_apply {l m n o : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n o ℝ) (i : l) (j : o) :
    (A * B * C) i j = (fun a => A i a) ⬝ᵥ (B *ᵥ fun k => C k j) := by sorry
