-- Prove2me | Theorems.hex_ca.hex_1b.Thm_BN_idxZ0_ne_idxZ
-- name    : BN.idxZ0_ne_idxZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:25.641587+00:00
-- url     : https://prove2.me/theorems/ca1b3b8a-527f-58ba-a597-fa3cc5ddbaae
-- title:
--   BN: idx Z0 ne idx Z
-- statement:
--   The BN construction uses the idx Z0 ne idx Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L82-L83
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L82-L83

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

theorem BN.idxZ0_ne_idxZ (i : Fin k) : (idxZ0 : ConfigIdx k p) ≠ idxZ i := by sorry
