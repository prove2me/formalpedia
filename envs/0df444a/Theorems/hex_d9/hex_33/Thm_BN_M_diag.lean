-- Prove2me | Theorems.hex_d9.hex_33.Thm_BN_M_diag
-- name    : BN.M_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:23.046743+00:00
-- url     : https://prove2.me/theorems/d933a94d-3aac-5461-a596-130034b7d797
-- title:
--   BN: M diag
-- statement:
--   The BN construction uses the M diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L267-L311
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L267-L311

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem BN.M_diag {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (X : Matrix n n ℝ) (a : n) :
    M X a a =
      X a a ^ 2 +
        ∑ q, (if a < q ∧ X a q < 0 then X a q ^ 2 else 0) +
          ∑ u, (if u < a ∧ X u a < 0 then X u a ^ 2 else 0) := by sorry
