-- Prove2me | Theorems.hex_97.hex_29.Thm_BN_elimGramZLead_succ
-- name    : BN.elimGramZLead_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:13:06.572699+00:00
-- url     : https://prove2.me/theorems/97291f38-72a6-5dd5-8b96-ecf576f06128
-- title:
--   BN: elim Gram ZLead succ
-- statement:
--   The BN construction uses the elim Gram ZLead succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1929-L1950
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1929-L1950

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

theorem BN.elimGramZLead_succ (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (hm : m + 1 ≤ k) :
    elimGramZLead s t ρ x hm =
      elimGramZLead s t ρ x (Nat.le_of_succ_le hm) +
        (1 / elimPivot s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩) •
          vecMulVec (elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩)
            (elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩) := by sorry
