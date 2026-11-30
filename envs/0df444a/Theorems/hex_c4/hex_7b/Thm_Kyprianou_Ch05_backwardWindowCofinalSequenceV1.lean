-- Prove2me | Theorems.hex_c4.hex_7b.Thm_Kyprianou_Ch05_backwardWindowCofinalSequenceV1
-- name    : Kyprianou.Ch05.backwardWindowCofinalSequenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:11:56.360798+00:00
-- url     : https://prove2.me/theorems/c47b7f33-1c5e-57eb-ada1-f3d81695773d
-- title:
--   backwardWindowCofinalSequenceV1
-- statement:
--   A simple increasing sequence of positive spatial lower endpoints is cofinal below any fixed positive level.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.backwardWindowCofinalSequenceV1
    (x : ℝ) (hx : 0 < x) :
    ∃ r : ℕ → ℝ, Monotone r ∧ (∀ n, 0 < r n ∧ r n < x) ∧
      (∀ y : ℝ, y < x → ∃ n, y < r n) := by sorry
