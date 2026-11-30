-- Prove2me | Theorems.hex_d9.hex_47.Thm_BN_det_row3Triple
-- name    : BN.det_row3Triple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:18.023442+00:00
-- url     : https://prove2.me/theorems/d947bad1-8e53-56f4-9195-1066927e765f
-- title:
--   BN: det row3 Triple
-- statement:
--   The BN construction uses the det row3 Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L124-L130
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L124-L130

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

theorem BN.det_row3Triple (t u v : ℝ) :
    (row3Triple (f := f) t u v).det =
      (u - t) * (f v - f t) - (v - t) * (f u - f t) := by sorry
