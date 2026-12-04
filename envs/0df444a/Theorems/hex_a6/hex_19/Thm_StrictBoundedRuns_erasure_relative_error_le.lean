-- Prove2me | Theorems.hex_a6.hex_19.Thm_StrictBoundedRuns_erasure_relative_error_le
-- name    : StrictBoundedRuns.erasure_relative_error_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:44.075762+00:00
-- url     : https://prove2.me/theorems/a6191bd9-a50b-5ebd-9bc6-8d07ca6aef59
-- title:
--   Relative erasure error is bounded by the reciprocal heights of the marked states
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   Rational rows (`collatzStrictBoundedRunsEmbedding`): $\sigma=7/81$ (`erasureShift`), $\mu_a=3^{t_a}/2^{b_a}$ (`erasureSlope`), `erasurePrediction e E x0` omits the translation $\sigma$ at the marked rows in $E$ and `erasureSuffix e i n` $=\prod_{i\le j<n}\mu_{e_j}$.
--
--   **Theorem.** Under the rational rows $x_{i+1}=\mu_{e_i}(x_i+\sigma)$ with $x_i>0$ at the marked rows $i\in E$, $i<n$, and $x_n>0$,
--
--   $$\frac{x_n-\mathrm{pred}_E(x_0)_n}{x_n}\ \le\ \sigma\sum_{i<n,\ i\in E}\frac{1}{x_i}.$$
--
--   The error of omitting the translation at marked rows is controlled by the actual marked states and the true terminal state.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem erasure_relative_error_le.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem erasure_relative_error_le
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hpos : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), 0 < x i)
    (hn : 0 < x n) :
    (x n - erasurePrediction e E (x 0) n) / x n ≤
      erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) := by sorry

end StrictBoundedRuns
