-- Prove2me | Theorems.hex_cb.hex_69.Thm_BN_idxZ0_lt_idxZ
-- name    : BN.idxZ0_lt_idxZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:30.997878+00:00
-- url     : https://prove2.me/theorems/cb694c4e-a30a-4760-a4f8-965825978bb7
-- title:
--   BN: idx Z0 lt idx Z
-- statement:
--   The BN construction uses the idx Z0 lt idx Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L64-L66
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L64-L66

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

theorem BN.idxZ0_lt_idxZ (i : Fin k) : (idxZ0 : ConfigIdx k p) < idxZ i := by sorry
