-- Prove2me | Theorems.hex_60.hex_80.Thm_Kyprianou_Ch08_StageB_antitoneENNRealInfimumOfRealLimitV1
-- name    : Kyprianou.Ch08.StageB.antitoneENNRealInfimumOfRealLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:01:55.084539+00:00
-- url     : https://prove2.me/theorems/6080a59e-7e93-5523-8972-254e075b2272
-- title:
--   Infimum of an antitone nonnegative sequence with a real limit
-- statement:
--   If an antitone extended nonnegative sequence equals the ofReal image of a convergent real sequence, its infimum is the image of the same limit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Topology
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.antitoneENNRealInfimumOfRealLimitV1 (g : ℕ → ℝ≥0∞) (f : ℕ → ℝ) (z : ℝ)
    (hg : Antitone g) (he : ∀ n, g n = ENNReal.ofReal (f n))
    (hf : Tendsto f atTop (𝓝 z)) :
    (⨅ n, g n) = ENNReal.ofReal z := by sorry
