-- Prove2me | Theorems.hex_99.hex_b4.Thm_BN_elimPivot_succ
-- name    : BN.elimPivot_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:12:18.865937+00:00
-- url     : https://prove2.me/theorems/99b41342-872c-5401-b37c-8b3c2c542695
-- title:
--   BN: elim Pivot succ
-- statement:
--   The BN construction uses the elim Pivot succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1903-L1927
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1903-L1927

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

theorem BN.elimPivot_succ (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) :
    elimPivot s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩ =
      schurComplementEntry (elimZLead s t ρ x hm) Fin.castSucc
        (Fin.last m) (Fin.last m) := by sorry
