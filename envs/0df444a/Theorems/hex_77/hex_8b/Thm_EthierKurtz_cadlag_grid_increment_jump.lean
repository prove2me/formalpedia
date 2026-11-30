-- Prove2me | Theorems.hex_77.hex_8b.Thm_EthierKurtz_cadlag_grid_increment_jump
-- name    : EthierKurtz.cadlag_grid_increment_jump
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:09.916197+00:00
-- url     : https://prove2.me/theorems/778ba346-a307-5315-ac12-763e233c0a12
-- title:
--   Fine-grid increments of a càdlàg path are bounded by its jumps
-- statement:
--   Let $x:[0,\infty)\to\mathbb R$ be a càdlàg function, i.e. right-continuous with left limits $x(t-)$ at every $t>0$. Fix $T\ge 0$ and $\varepsilon>0$. Suppose that for infinitely many $m\in\mathbb N$ there is an integer $k\ge 0$ such that
--
--   $$
--   \frac{k+1}{2^m}\le T\qquad\text{and}\qquad \Big|x\Big(\frac{k+1}{2^m}\Big)-x\Big(\frac{k}{2^m}\Big)\Big|\ge\varepsilon .
--   $$
--
--   Then $x$ has a jump of size at least $\varepsilon$ in $(0,T]$: there is $t$ with $0<t\le T$ and
--
--   $$
--   |x(t)-x(t-)|\ge\varepsilon .
--   $$
--
--   In other words, the largest increment of a càdlàg path over the dyadic grid of mesh $2^{-m}$ on $[0,T]$ has $\limsup_{m\to\infty}$ at most the largest jump on $(0,T]$. This is the standard compactness fact used to compare grid oscillations with jumps when passing from discrete-time to continuous-time martingale estimates.
--
--   **Formalization Note** The left limit is Mathlib's `Function.leftLim`. Time is `ℝ≥0`, and the grid points are written `(k : ℝ≥0) / 2 ^ m`.
-- source:
--   Ethier, Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 3, Section 10 (Lemma 3.10.1 type relation between modulus and jumps)

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- If dyadic-grid increments of size `≥ ε` occur at arbitrarily fine scales, a càdlàg
function has a jump of size `≥ ε`. -/
theorem cadlag_grid_increment_jump (x : ℝ≥0 → ℝ)
    (hrc : ∀ t, ContinuousWithinAt x (Set.Ici t) t)
    (hll : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto x (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (h : ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T ∧
      ε ≤ |x (((k : ℝ≥0) + 1) / 2 ^ m) - x ((k : ℝ≥0) / 2 ^ m)|) :
    ∃ t, 0 < t ∧ t ≤ T ∧ ε ≤ |x t - Function.leftLim x t| := by sorry
end EthierKurtz
