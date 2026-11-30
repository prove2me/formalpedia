-- Prove2me | Theorems.hex_d6.hex_c5.Thm_BN_configVec_z
-- name    : BN.configVec_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:19:18.101205+00:00
-- url     : https://prove2.me/theorems/d6c51417-144e-54d6-860d-e36f7383bf74
-- title:
--   BN: config Vec z
-- statement:
--   The BN construction uses the config Vec z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L141-L143
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L141-L143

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

theorem BN.configVec_z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) :
    configVec s t ρ x (idxZ i) = zVec s t i := by sorry
