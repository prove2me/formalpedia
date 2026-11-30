-- Prove2me | Theorems.hex_8e.hex_30.Thm_WeightedCache3SUMRefinement_e1ae71d_WeightedCache_deficit_generating_sum
-- name    : WeightedCache3SUMRefinement_e1ae71d.WeightedCache.deficit_generating_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:06:12.290128+00:00
-- url     : https://prove2.me/theorems/8e301165-0aec-45c6-a586-462a21858ed9
-- title:
--   deficit_generating_sum
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Cache.lean#L104-L122
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Cache.lean#L104-L122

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

theorem WeightedCache3SUMRefinement_e1ae71d.WeightedCache.deficit_generating_sum {N : ℕ} (c : Fin 3 → ℕ) (Q : Word N) (z : ℝ) :
    (∑ R : Word N, if Below R Q then z ^ deficit c Q R else 0) =
      ∏ i : Fin N, ∑ r : Fin 3, digitWeight c z (Q i) r := by sorry
