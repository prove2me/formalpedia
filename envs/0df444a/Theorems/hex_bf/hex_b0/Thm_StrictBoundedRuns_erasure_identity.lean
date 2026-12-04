-- Prove2me | Theorems.hex_bf.hex_b0.Thm_StrictBoundedRuns_erasure_identity
-- name    : StrictBoundedRuns.erasure_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T23:21:44.221416+00:00
-- url     : https://prove2.me/theorems/bfb0d32f-d6da-526c-864e-99473574edd7
-- title:
--   Exact erasure identity for rational affine rows
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`: $x$ native and every guard along $w$ holds) and $K(w)=\sum_{a\in w}b_a$ (`wordClock`) from `collatzStrictBoundedRuns`.
--
--   Rational rows (`collatzStrictBoundedRunsEmbedding`): $\sigma=7/81$ (`erasureShift`), $\mu_a=3^{t_a}/2^{b_a}$ (`erasureSlope`), `erasurePrediction e E x0` omits the translation $\sigma$ at the marked rows in $E$ and `erasureSuffix e i n` $=\prod_{i\le j<n}\mu_{e_j}$.
--
--   **Theorem.** Let $x_0,\dots,x_n$ be rationals with $x_{i+1}=\mu_{e_i}(x_i+\sigma)$ for $i<n$, and let $E$ be a set of marked rows. Then
--
--   $$x_n-\mathrm{pred}_E(x_0)_n\ =\ \sigma\sum_{i<n,\ i\in E}\ \prod_{i\le j<n}\mu_{e_j},$$
--
--   where $\mathrm{pred}_E$ is the prediction that omits $\sigma$ at the marked rows. No positivity of $x$ and no integer guards are needed.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR12.lean, sha256 3100171a595cbaa333df840e2cd3740946038aa2a82fde9b16fa695717189c7c. Original formalization of this contribution; no external source. Theorem erasure_identity.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_47.hex_a4.Def_collatzStrictBoundedRunsEmbedding

namespace StrictBoundedRuns

theorem erasure_identity
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift)) :
    x n - erasurePrediction e E (x 0) n =
      erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), erasureSuffix e i n) := by sorry

end StrictBoundedRuns
