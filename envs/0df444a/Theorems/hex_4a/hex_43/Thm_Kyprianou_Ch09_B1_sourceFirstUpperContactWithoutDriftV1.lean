-- Prove2me | Theorems.hex_4a.hex_43.Thm_Kyprianou_Ch09_B1_sourceFirstUpperContactWithoutDriftV1
-- name    : Kyprianou.Ch09.B1.sourceFirstUpperContactWithoutDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:40:53.277289+00:00
-- url     : https://prove2.me/theorems/4a432485-90d0-528d-afb9-0ff53c25c1a0
-- title:
--   Exact level at the first upper entrance of a bounded-upward-speed path
-- statement:
--   For a right-continuous real path starting at or below the level and having bounded upward speed, either weak or strict upper entrance, if finite, hits the specified level exactly.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open Set Topology Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- For a bounded-upward-speed càdlàg path, finite first upper entrance is
at the level, for either a weak or a strict comparison. No assumption
of eventual entrance is needed. -/

theorem Kyprianou.Ch09.B1.sourceFirstUpperContactWithoutDriftV1 (f : ℝ≥0 → ℝ) (x d : ℝ) (h0 : f 0 ≤ x)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hGrowth : ∀ s t : ℝ≥0, s ≤ t → f t ≤ f s + d * ((t : ℝ) - s))
    (G : ℝ → Prop) (hGweak : ∀ y, G y → x ≤ y) (hGstrict : ∀ y, x < y → G y) :
    let τ := sInf {v : WithTop ℝ≥0 | ∃ t : ℝ≥0, 0 < t ∧ G (f t) ∧ v = (t : WithTop ℝ≥0)}
    (∀ s : ℝ≥0, (s : WithTop ℝ≥0) < τ → f s ≤ x) ∧
      ∀ u : ℝ≥0, τ = (u : WithTop ℝ≥0) → f u = x := by sorry
