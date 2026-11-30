-- Prove2me | Theorems.hex_a3.hex_f8.Thm_BN_elimGramZLead_full
-- name    : BN.elimGramZLead_full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:16:16.459441+00:00
-- url     : https://prove2.me/theorems/a3f8cee1-4f27-5eea-a555-3f7a86ac2aaf
-- title:
--   BN: elim Gram ZLead full
-- statement:
--   The BN construction uses the elim Gram ZLead full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2003-L2009
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L2003-L2009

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

theorem BN.elimGramZLead_full (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) :
    elimGramZLead s t ρ x le_rfl =
      ∑ j : Fin k,
        (elimPivot s t ρ x j)⁻¹ •
          vecMulVec (elimRes s t ρ x j) (elimRes s t ρ x j) := by sorry
