-- Prove2me | Theorems.hex_7e.hex_16.Thm_BN_elimZLead_last_col
-- name    : BN.elimZLead_last_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:12:41.694143+00:00
-- url     : https://prove2.me/theorems/7e16d819-487e-5c8a-8a6c-4ea1794ad391
-- title:
--   BN: elim ZLead last col
-- statement:
--   The BN construction uses the elim ZLead last col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1846-L1855
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1846-L1855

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

theorem BN.elimZLead_last_col (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) (i : Fin m) :
    elimZLead s t ρ x hm i.castSucc (Fin.last m) =
      M (Xconfig s t ρ x)
        (idxZ (Fin.castLE (Nat.le_of_succ_le hm) i))
        (idxZ ⟨m, Nat.lt_of_succ_le hm⟩) := by sorry
