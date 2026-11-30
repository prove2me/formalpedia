-- Prove2me | Theorems.hex_51.hex_4c.Thm_BN_neg_one_div_le_neg_one_div_of_ge
-- name    : BN.neg_one_div_le_neg_one_div_of_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:42:28.893059+00:00
-- url     : https://prove2.me/theorems/514c83e4-434e-5e72-aa46-1ff4c40131ed
-- title:
--   BN: neg one div le neg one div of ge
-- statement:
--   EL09: a later positive `t α ≥ t j` keeps `-1/t` nondecreasing.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L789-L791
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L789-L791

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

theorem BN.neg_one_div_le_neg_one_div_of_ge {tα tj : ℝ} (hα : 0 < tα) (hj : 0 < tj) (h : tj ≤ tα) :
    -1 / tj ≤ -1 / tα := by sorry
