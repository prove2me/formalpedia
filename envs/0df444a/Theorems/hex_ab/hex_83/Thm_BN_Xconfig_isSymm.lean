-- Prove2me | Theorems.hex_ab.hex_83.Thm_BN_Xconfig_isSymm
-- name    : BN.Xconfig_isSymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:11.568053+00:00
-- url     : https://prove2.me/theorems/ab83e91b-54c8-41db-b7e6-7c8df67702dc
-- title:
--   BN: Xconfig is Symm
-- statement:
--   The BN construction uses the Xconfig is Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L168-L172
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L168-L172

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

theorem BN.Xconfig_isSymm (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (Xconfig s t ρ x).IsSymm := by sorry
