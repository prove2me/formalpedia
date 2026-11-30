-- Prove2me | Theorems.hex_d4.hex_d7.Thm_BN_row3_two
-- name    : BN.row3_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:42.726049+00:00
-- url     : https://prove2.me/theorems/d4d7a46d-a036-56cb-a16b-d9f53a0a7e33
-- title:
--   BN: row3 two
-- statement:
--   The BN construction uses the row3 two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L71-L72
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L71-L72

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

theorem BN.row3_two (f : ℝ → ℝ) (t : ℝ) : row3 f t 2 = f t := by sorry
