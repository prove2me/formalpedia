-- Prove2me | Theorems.hex_be.hex_d1.Thm_WeightedCache3SUMRefinement_e1ae71d_WeightedCache_bank_generating_sum
-- name    : WeightedCache3SUMRefinement_e1ae71d.WeightedCache.bank_generating_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:06:12.999189+00:00
-- url     : https://prove2.me/theorems/bed12dcb-20b1-46b5-ab66-037e85aa4a52
-- title:
--   bank_generating_sum
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Cache.lean#L73-L78
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Cache.lean#L73-L78

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_79.hex_ea.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Cache
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.WeightedCache
open Finset

theorem WeightedCache3SUMRefinement_e1ae71d.WeightedCache.bank_generating_sum (N : ℕ) (c : Fin 3 → ℕ) (y : ℝ) :
    (∑ R : Word N, y ^ cost c R) = (∑ d : Fin 3, y ^ c d) ^ N := by sorry
