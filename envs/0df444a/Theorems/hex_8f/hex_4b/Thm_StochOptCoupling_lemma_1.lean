-- Prove2me | Theorems.hex_8f.hex_4b.Thm_StochOptCoupling_lemma_1
-- name    : StochOptCoupling.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:18.957402+00:00
-- url     : https://prove2.me/theorems/8f4b5e4b-90af-54db-ad20-d2458e176eda
-- title:
--   Lemma 1 — a countable family of continuous functions in C approximates every g ∈ C pointwise from above
-- statement:
--   Let $X$ be compact Polish and $C$ satisfy the standing assumptions of Section 2. There is a countable set $\hat C\subseteq C\cap C(X)$ of continuous functions such that for every $g\in C$ there is a sequence $(g_n)\subseteq\hat C$ with $g_n\ge g$ for all $n$ and $g_n\to g$ pointwise.
--
--   Differences from the source:
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Lemma 1, p. 49 (PDF 49)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

/-- **Lemma 1** (arXiv:2603.11448v1, Lemma 1, p. 49). Under the standing assumptions of Section 2,
there is a countable set `Ĉ ⊆ C ∩ C(X)` of continuous functions such that every `g ∈ C` is the
pointwise limit of a sequence in `Ĉ` lying above `g`. -/
theorem lemma_1 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C) :
    ∃ Ĉ : Set (X → ℝ), Ĉ.Countable ∧ (∀ h ∈ Ĉ, h ∈ C ∧ Continuous h) ∧
      ∀ g ∈ C, ∃ u : ℕ → X → ℝ, (∀ n, u n ∈ Ĉ) ∧ (∀ n, g ≤ u n) ∧
        ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)) := by sorry

end StochOptCoupling
