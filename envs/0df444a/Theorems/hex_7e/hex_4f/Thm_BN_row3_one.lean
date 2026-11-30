-- Prove2me | Theorems.hex_7e.hex_4f.Thm_BN_row3_one
-- name    : BN.row3_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:12:51.724246+00:00
-- url     : https://prove2.me/theorems/7e4ffcd5-28a5-550c-9ed9-c357a8722bc0
-- title:
--   BN: row3 one
-- statement:
--   The BN construction uses the row3 one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L70-L70
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L70-L70

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.row3_one (f : ℝ → ℝ) (t : ℝ) : row3 f t 1 = t := by sorry

attribute [defeq] BN.row3_one
