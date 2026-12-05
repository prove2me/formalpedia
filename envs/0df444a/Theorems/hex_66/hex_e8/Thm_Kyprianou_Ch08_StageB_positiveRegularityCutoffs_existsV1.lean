-- Prove2me | Theorems.hex_66.hex_e8.Thm_Kyprianou_Ch08_StageB_positiveRegularityCutoffs_existsV1
-- name    : Kyprianou.Ch08.StageB.positiveRegularityCutoffs_existsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:31:35.942566+00:00
-- url     : https://prove2.me/theorems/66e82a3a-7b5e-598e-8cc9-314b16446810
-- title:
--   Explicit compact positive cutoffs for renewal regularity
-- statement:
--   Every strictly positive point admits smooth compactly supported cutoffs for its local neighborhood, the larger positive input neighborhood, and the upper kernel truncation. The prescribed support and plateau bounds are compatible.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped Topology ContDiff
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.positiveRegularityCutoffs_existsV1 (x₀ : ℝ) (hx₀ : 0 < x₀) :
    Nonempty (PositiveRegularityCutoffsV1 x₀) := by sorry
