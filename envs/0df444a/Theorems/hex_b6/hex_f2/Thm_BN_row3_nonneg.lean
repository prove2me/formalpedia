-- Prove2me | Theorems.hex_b6.hex_f2.Thm_BN_row3_nonneg
-- name    : BN.row3_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:16:10.225771+00:00
-- url     : https://prove2.me/theorems/b6f2dd72-9685-4168-a174-0f1e7fae7c75
-- title:
--   BN: row3 nonneg
-- statement:
--   The BN construction uses the row3 nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L78-L83
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L78-L83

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

theorem BN.row3_nonneg (hfnn : ∀ x, 0 ≤ x → 0 ≤ f x) {t : ℝ} (ht : 0 < t) (j : Fin 3) :
    0 ≤ row3 f t j := by sorry
