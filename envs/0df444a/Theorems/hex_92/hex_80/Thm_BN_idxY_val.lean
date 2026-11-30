-- Prove2me | Theorems.hex_92.hex_80.Thm_BN_idxY_val
-- name    : BN.idxY_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:19.672398+00:00
-- url     : https://prove2.me/theorems/928087d1-e9ed-5a3e-b53a-fc1c4616be93
-- title:
--   BN: idx Y val
-- statement:
--   The BN construction uses the idx Y val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L61-L62
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L61-L62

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

theorem BN.idxY_val (j : Fin p) : (idxY (k := k) j).val = k + 1 + j.val := by sorry
