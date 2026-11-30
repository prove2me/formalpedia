-- Prove2me | Theorems.hex_72.hex_a5.Thm_BN_neg_one_div_le_neg_one_div
-- name    : BN.neg_one_div_le_neg_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:22:52.212115+00:00
-- url     : https://prove2.me/theorems/72a54225-5800-44a1-950d-6e9b83cc2a1c
-- title:
--   BN: neg one div le neg one div
-- statement:
--   Reciprocal is antitone on `(0, ∞)`, so `-1/t` is increasing in `t > 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L771-L774
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L771-L774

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

theorem BN.neg_one_div_le_neg_one_div {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s ≤ t) :
    -1 / s ≤ -1 / t := by sorry
