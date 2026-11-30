-- Prove2me | Theorems.hex_d9.hex_2c.Thm_BN_mulVec_sum_last
-- name    : BN.mulVec_sum_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:08:30.927253+00:00
-- url     : https://prove2.me/theorems/d92c6e82-67e7-5907-bb8f-91ae168c5c07
-- title:
--   BN: mul Vec sum last
-- statement:
--   The BN construction uses the mul Vec sum last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1703-L1708
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1703-L1708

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

theorem BN.mulVec_sum_last {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : Fin (m + 1) → ℝ) :
    (Z *ᵥ x) (Fin.last m) =
      (fun i : Fin m => Z (Fin.last m) i.castSucc) ⬝ᵥ (fun j => x j.castSucc) +
        Z (Fin.last m) (Fin.last m) * x (Fin.last m) := by sorry
