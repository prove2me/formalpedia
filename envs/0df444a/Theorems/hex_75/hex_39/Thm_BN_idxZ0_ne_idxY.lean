-- Prove2me | Theorems.hex_75.hex_39.Thm_BN_idxZ0_ne_idxY
-- name    : BN.idxZ0_ne_idxY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:56.222994+00:00
-- url     : https://prove2.me/theorems/7539b151-c72a-5826-9c3b-48632537ae3f
-- title:
--   BN: idx Z0 ne idx Y
-- statement:
--   The BN construction uses the idx Z0 ne idx Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L85-L86
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L85-L86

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

theorem BN.idxZ0_ne_idxY (j : Fin p) : (idxZ0 : ConfigIdx k p) ≠ idxY j := by sorry
