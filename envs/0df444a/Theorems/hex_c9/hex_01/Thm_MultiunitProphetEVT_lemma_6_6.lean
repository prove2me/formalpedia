-- Prove2me | Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
-- name    : MultiunitProphetEVT.lemma_6_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:58:34.822885+00:00
-- url     : https://prove2.me/theorems/c901265a-6242-5929-a023-7183125e2e19
-- title:
--   Lemma 6.6 — one-step CE recursion (corrected: threshold $0$ at $k=n$)
-- statement:
--   Let $F$ be a continuous distribution over $\mathbb R_+$ with finite mean. For integers $n>1$ and $1\le k\le n$, with $q=F^{\leftarrow}(1-k/n)$ for $k<n$ and $q=0$ for $k=n$,
--   $$V^{ce}(n,k)=\frac knV^{ce}(n-1,k-1)+\int_q^{x^*}\bar F(u)\,du+q\,\frac kn+\Big(1-\frac kn\Big)V^{ce}(n-1,k).$$
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - reading: the statement does not repeat continuity of F → Continuous (cdf μ); reason: Section 4's standing assumption 'Specifically, suppose F is continuous' (p. 8, PDF 8) governs every CE result
--   - encoding: no finite-mean hypothesis in the statement (V^dp, µ_{n,k}, V^ce read as numbers) → Integrable (fun x => x) μ; reason: excludes only laws with E[X] = ∞, for which V^dp(n,k), V^ce(n,k) and µ_{n,k} are +∞ and the quantities in the statement are undefined (Bochner's integral would return 0)
--   - reading: n > 1, k ≥ 1 → n > 1, 1 ≤ k ≤ n; reason: the model's standing k ≤ n (p. 6); for k > n the level 1 − k/n is negative and k/n is not a probability
--   - correction: q = F←(1 − k/n) also at k = n, where F←(0) = −∞ → q = 0 at k = n; reason: at k = n the printed ∫_{−∞}^{x*} F̄ = +∞ and q·k/n = −∞; q = 0 has F̄(0) = 1 for continuous F on R+ and gives recursion (8) at j = t (accept every arrival, V^ce(n,n) = E[X] + V^ce(n−1,n−1)); excluded cases: none
--   - encoding: ∫_q^{x*} F̄(u) du → ∫ u in Ioi q, tailF μ u; reason: F̄ = 0 beyond x*
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Lemma 6.6, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Set

/-- **Lemma 6.6** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Lemma 6.6, p. 13 (PDF 13)). For integers `n > 1` and `k ≥ 1`,
`V^ce(n, k) = (k/n) V^ce(n−1, k−1) + ∫_{F←(1−k/n)}^{x*} F̄(u) du + F←(1 − k/n)·(k/n)
+ (1 − k/n) V^ce(n−1, k)`.

**Formalization Note.**
* Standing assumptions: `F` over `ℝ₊` (p. 6) and continuous (Section 4, p. 8); finite mean
  excludes only the case where both sides are `+∞`.
* `k ≤ n` is the model's standing `k ≤ n` (p. 6); for `k > n` the quantile level `1 − k/n` is
  negative and `k/n` is not a probability.
* Correction (boundary convention): at `k = n` the printed `F←(1 − k/n) = F←(0) = −∞` makes the
  integral `+∞` and the product `−∞`; it is read as `q = 0`, a point with `F̄(q) = 1` for a
  continuous law on `ℝ₊`, which gives the source's own recursion (8) at `j = t` (accept every
  arrival: `V^ce(n, n) = E[X] + V^ce(n−1, n−1)`). For `k < n` the threshold is `F←(1 − k/n)`.
* `∫_q^{x*} F̄` is `∫_{(q, ∞)} F̄` (`F̄ = 0` beyond `x*`). -/
theorem lemma_6_6 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (hmean : Integrable (fun x : ℝ => x) μ)
    (n k : ℕ) (hn : 1 < n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ceVal μ n k =
      (k : ℝ) / n * ceVal μ (n - 1) (k - 1) +
        (∫ u in Ioi (if k < n then ResAllocGaps.quantile μ (1 - (k : ℝ) / n) else 0), tailF μ u) +
        (if k < n then ResAllocGaps.quantile μ (1 - (k : ℝ) / n) else 0) * ((k : ℝ) / n) +
        (1 - (k : ℝ) / n) * ceVal μ (n - 1) k := by sorry

end MultiunitProphetEVT
