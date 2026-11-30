-- Prove2me | Theorems.hex_98.hex_e0.Thm_BN_M_apply_diag_of_isSymm
-- name    : BN.M_apply_diag_of_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:08:24.529691+00:00
-- url     : https://prove2.me/theorems/98e0f674-7371-55de-9c2e-fa947d89ba81
-- title:
--   BN: M apply diag of is Symm
-- statement:
--   The BN construction uses the M apply diag of is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L342-L389
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L342-L389

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.M_apply_diag_of_isSymm (X : Matrix n n ℝ) (hX : X.IsSymm) (i : n) :
    M X i i =
      X i i * X i i +
        ∑ j : n, if i ≠ j ∧ X i j < 0 then (X i j) ^ 2 else 0 := by sorry
