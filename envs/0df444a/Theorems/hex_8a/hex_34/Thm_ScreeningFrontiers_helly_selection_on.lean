-- Prove2me | Theorems.hex_8a.hex_34.Thm_ScreeningFrontiers_helly_selection_on
-- name    : ScreeningFrontiers.helly_selection_on
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:09.489825+00:00
-- url     : https://prove2.me/theorems/8a344208-abba-5ba0-94a9-9ce584fe2e18
-- title:
--   Helly's selection theorem on an arbitrary set of reals
-- statement:
--   Let $T \subseteq \mathbb R$ be any set and $(f_n)$ a sequence of functions that are nondecreasing on $T$ and uniformly bounded on $T$: $|f_n(t)| \le B$ for all $n$ and $t \in T$. Then some subsequence $(f_{\varphi(k)})$ converges at every point of $T$:
--   $$\forall t \in T,\ \exists L \in \mathbb R:\quad f_{\varphi(k)}(t) \xrightarrow[k\to\infty]{} L .$$
--
--   The paper uses Helly's selection theorem to extract a pointwise convergent subsequence of optimal monotone allocation rules and indirect utilities when proving that an optimal mechanism exists.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, completion of the proof of Theorem 1, Appendix A.1.5, p. 57 (Helly's selection theorem; Fuchino and Plewik 1999, Theorem 7)

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Helly's selection theorem on an arbitrary set of reals.** Every sequence of functions that
are monotone on `T ⊆ ℝ` and uniformly bounded on `T` has a subsequence converging at every point
of `T`. (Used for the existence of an optimal mechanism, arXiv:2602.20087v2, p. 57.) -/
theorem helly_selection_on (T : Set ℝ) (f : ℕ → ℝ → ℝ) (B : ℝ)
    (hmono : ∀ n, MonotoneOn (f n) T) (hB : ∀ n, ∀ t ∈ T, |f n t| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ∈ T, ∃ L : ℝ,
      Filter.Tendsto (fun k => f (φ k) t) Filter.atTop (nhds L) := by sorry

end ScreeningFrontiers
