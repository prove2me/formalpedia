-- Prove2me | Theorems.hex_54.hex_20.Thm_BN_extendByZeroT_y_y
-- name    : BN.extendByZeroT_y_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:49:05.911327+00:00
-- url     : https://prove2.me/theorems/5420061f-6733-585c-9afb-d75c2ff0563c
-- title:
--   BN: extend By Zero T y y
-- statement:
--   The BN construction uses the extend By Zero T y y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1372-L1374
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1372-L1374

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

theorem BN.extendByZeroT_y_y (R : Matrix (Fin p) (Fin p) ℝ) (j ℓ : Fin p) :
    extendByZeroT (k := k) R (idxY j) (idxY ℓ) = R j ℓ := by sorry
