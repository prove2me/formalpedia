-- Prove2me | Theorems.hex_61.hex_0d.Thm_BN_submatrix_elim_eq_fromBlocks
-- name    : BN.submatrix_elim_eq_fromBlocks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:39:04.497753+00:00
-- url     : https://prove2.me/theorems/610da93c-374b-522c-883c-3222041688a2
-- title:
--   BN: submatrix elim eq from Blocks
-- statement:
--   The BN construction uses the submatrix elim eq from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L51-L57
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L51-L57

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.submatrix_elim_eq_fromBlocks (A : Matrix ι ι ℝ) (e : Fin r → ι) (α j : ι) :
    A.submatrix (Sum.elim e fun _ : Fin 1 ↦ α) (Sum.elim e fun _ : Fin 1 ↦ j) =
      fromBlocks (A.submatrix e e) (A.submatrix e fun _ : Fin 1 ↦ j)
        (A.submatrix (fun _ : Fin 1 ↦ α) e)
        (A.submatrix (fun _ : Fin 1 ↦ α) fun _ : Fin 1 ↦ j) := by sorry
