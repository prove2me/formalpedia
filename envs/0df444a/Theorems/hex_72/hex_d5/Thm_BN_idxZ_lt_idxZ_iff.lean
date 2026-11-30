-- Prove2me | Theorems.hex_72.hex_d5.Thm_BN_idxZ_lt_idxZ_iff
-- name    : BN.idxZ_lt_idxZ_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:02.011652+00:00
-- url     : https://prove2.me/theorems/72d5520a-b9bb-54e4-8a34-a14614e4b5ca
-- title:
--   BN: idx Z lt idx Z iff
-- statement:
--   The BN construction uses the idx Z lt idx Z iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L77-L80
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L77-L80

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

theorem BN.idxZ_lt_idxZ_iff {i h : Fin k} :
    (idxZ i : ConfigIdx k p) < idxZ h ↔ i < h := by sorry
