-- Prove2me | Theorems.hex_a5.hex_3a.Thm_BN_elimColZLead_castSucc
-- name    : BN.elimColZLead_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:09:42.88896+00:00
-- url     : https://prove2.me/theorems/a53ab288-aff5-5ca4-9cfa-925fff8e0322
-- title:
--   BN: elim Col ZLead cast Succ
-- statement:
--   The BN construction uses the elim Col ZLead cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1831-L1836
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1831-L1836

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

theorem BN.elimColZLead_castSucc (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) (α : ConfigIdx k p) :
    (fun i : Fin m => elimColZLead s t ρ x hm α i.castSucc) =
      elimColZLead s t ρ x (Nat.le_of_succ_le hm) α := by sorry
