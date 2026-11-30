-- Prove2me | Theorems.hex_48.hex_ca.Thm_SortingCounterexamples_Optimal_UB_grunbaum
-- name    : SortingCounterexamples.Optimal.UB.grunbaum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:11.421193+00:00
-- url     : https://prove2.me/theorems/48ca1b07-9cc8-5855-b116-40ee514a447b
-- title:
--   Grünbaum inequality for measurable log-concave densities with finite mean
-- statement:
--   Let $p$ be a measurable log-concave probability density on $\mathbb R^n$ with finite first moment, and let
--   $$c=\int_{\mathbb R^n} x\,p(x)\,dx$$
--   be its barycenter. Then every closed halfspace $H=\{x:\ b\le\langle a,x\rangle\}$ that contains $c$ satisfies
--   $$\int_H p(x)\,dx\ \ge\ \frac1e .$$
--
--   This is Theorem 4.1 of the source (Grünbaum's inequality for log-concave densities) under the additional hypotheses that $p$ is Borel measurable and has a finite first moment; these hold for the weights of the update (1), which is how it is used in Lemma 4.3.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 4.1 (Grünbaum; Lovász–Vempala 2007, Lemma 5.12)

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn

open MeasureTheory

namespace SortingCounterexamples.Optimal

/-- Grünbaum's inequality for a measurable log-concave probability density `p` on `ℝⁿ` with
finite first moment: every closed halfspace `{b ≤ ⟨a, x⟩}` containing the barycenter has
probability at least `1/e`. -/
theorem UB.grunbaum {n : ℕ} (p : (Fin n → ℝ) → ℝ) (hmeas : Measurable p)
    (hlc : ConvexOptimization.LogConcaveOn Set.univ p) (hmass : ∫ x, p x = 1)
    (hint : Integrable (fun x => p x • x)) (a : Fin n → ℝ) (b : ℝ)
    (hc : b ≤ ∑ i, a i * (∫ x, p x • x) i) :
    Real.exp (-1) ≤ ∫ x in {x : Fin n → ℝ | b ≤ ∑ i, a i * x i}, p x := by sorry

end SortingCounterexamples.Optimal
