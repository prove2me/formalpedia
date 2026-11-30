-- Prove2me | Theorems.hex_d2.hex_4c.Thm_BN_elimIDiag_nonneg
-- name    : BN.elimIDiag_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:58:37.777648+00:00
-- url     : https://prove2.me/theorems/d24cf28e-6628-54f9-b695-f3a6a685b360
-- title:
--   BN: elim IDiag nonneg
-- statement:
--   The BN construction uses the elim IDiag nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1056-L1063
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1056-L1063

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

theorem BN.elimIDiag_nonneg (s : Fin k → ℝ) (d : Fin k → ℝ)
    (hs : ∀ i, 0 < s i) (hd : ∀ i, 0 ≤ d i) {m : ℕ} (e : Fin m → Fin k)
    (a : Fin m.succ) : 0 ≤ elimIDiag s d e a := by sorry
