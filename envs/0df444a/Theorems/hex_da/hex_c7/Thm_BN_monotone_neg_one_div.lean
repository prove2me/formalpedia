-- Prove2me | Theorems.hex_da.hex_c7.Thm_BN_monotone_neg_one_div
-- name    : BN.monotone_neg_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:51:00.542891+00:00
-- url     : https://prove2.me/theorems/dac74dcc-3488-559e-b4f9-b2d4eab26ba0
-- title:
--   BN: monotone neg one div
-- statement:
--   EL08: if `t` is positive and monotone, then `i ↦ -1 / t i` is monotone and negative.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L780-L782
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L780-L782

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

theorem BN.monotone_neg_one_div {k : ℕ} {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) (hmono : Monotone t) :
    Monotone (fun i ↦ -1 / t i) := by sorry
