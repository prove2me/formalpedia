-- Prove2me | Theorems.hex_72.hex_aa.Thm_BN_not_lt_idxZ0
-- name    : BN.not_lt_idxZ0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:43.148586+00:00
-- url     : https://prove2.me/theorems/72aa0b1e-21fd-4ddf-a625-c4914afd2f40
-- title:
--   BN: not lt idx Z0
-- statement:
--   The BN construction uses the not lt idx Z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L91-L93
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L91-L93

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

theorem BN.not_lt_idxZ0 (α : ConfigIdx k p) : ¬ α < idxZ0 := by sorry
