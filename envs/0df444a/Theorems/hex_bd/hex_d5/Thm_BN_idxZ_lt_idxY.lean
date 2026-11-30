-- Prove2me | Theorems.hex_bd.hex_d5.Thm_BN_idxZ_lt_idxY
-- name    : BN.idxZ_lt_idxY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:39.769729+00:00
-- url     : https://prove2.me/theorems/bdd585e2-8f9c-513a-ade0-ac5f49d979e9
-- title:
--   BN: idx Z lt idx Y
-- statement:
--   The BN construction uses the idx Z lt idx Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L72-L75
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L72-L75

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

theorem BN.idxZ_lt_idxY (i : Fin k) (j : Fin p) : idxZ i < (idxY j : ConfigIdx k p) := by sorry
