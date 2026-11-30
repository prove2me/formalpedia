-- Prove2me | Theorems.hex_72.hex_85.Thm_BN_configVec_y
-- name    : BN.configVec_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:42.874062+00:00
-- url     : https://prove2.me/theorems/72853879-11fd-519c-9667-411a994e1d6c
-- title:
--   BN: config Vec y
-- statement:
--   The BN construction uses the config Vec y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L145-L147
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L145-L147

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

theorem BN.configVec_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin p) :
    configVec s t ρ x (idxY j) = yVec ρ x j := by sorry
