-- Prove2me | Theorems.hex_5e.hex_3a.Thm_BN_idxZ_ne_idxY
-- name    : BN.idxZ_ne_idxY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:55:14.89933+00:00
-- url     : https://prove2.me/theorems/5e3a911b-e16f-59ca-bba2-9afadde214fc
-- title:
--   BN: idx Z ne idx Y
-- statement:
--   The BN construction uses the idx Z ne idx Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L88-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L88-L89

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

theorem BN.idxZ_ne_idxY (i : Fin k) (j : Fin p) : idxZ i ≠ (idxY j : ConfigIdx k p) := by sorry
