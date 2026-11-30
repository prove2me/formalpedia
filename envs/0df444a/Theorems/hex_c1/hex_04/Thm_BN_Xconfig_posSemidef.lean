-- Prove2me | Theorems.hex_c1.hex_04.Thm_BN_Xconfig_posSemidef
-- name    : BN.Xconfig_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:49:58.239144+00:00
-- url     : https://prove2.me/theorems/c1045382-6370-4a84-b99e-35ec329bd382
-- title:
--   BN: Xconfig pos Semidef
-- statement:
--   The BN construction uses the Xconfig pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L174-L180
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L174-L180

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

theorem BN.Xconfig_posSemidef (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    (Xconfig s t ρ x).PosSemidef := by sorry
