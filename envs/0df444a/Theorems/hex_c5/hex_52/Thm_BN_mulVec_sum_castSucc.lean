-- Prove2me | Theorems.hex_c5.hex_52.Thm_BN_mulVec_sum_castSucc
-- name    : BN.mulVec_sum_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:08:29.207698+00:00
-- url     : https://prove2.me/theorems/c55287c6-b2d0-51ca-bdf3-96060c8b9904
-- title:
--   BN: mul Vec sum cast Succ
-- statement:
--   The BN construction uses the mul Vec sum cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1696-L1701
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1696-L1701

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
variable {k p : ℕ}
open Finset

theorem BN.mulVec_sum_castSucc {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : Fin (m + 1) → ℝ) (i : Fin m) :
    (Z *ᵥ x) i.castSucc =
      ((Z.submatrix Fin.castSucc Fin.castSucc) *ᵥ fun j => x j.castSucc) i +
        Z i.castSucc (Fin.last m) * x (Fin.last m) := by sorry
