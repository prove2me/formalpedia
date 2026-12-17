-- Prove2me | Theorems.hex_59.hex_95.Thm_AnonPricingLarge_corollary_1
-- name    : AnonPricingLarge.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:02:53.455706+00:00
-- url     : https://prove2.me/theorems/59952194-cb6e-595d-b760-fdfd0e996008
-- title:
--   Corollary 1 — without the large market assumption the worst case is $\Theta(\log k)$
-- statement:
--   **Corollary 1.** There are constants $c>0$ and $C>0$ such that for every $k\ge2$ the worst case $G(k)$ of $\mathrm{OPT}_k(F)/\mathrm{AP}_k(F)$ over all finite instances of quasi-regular value distributions satisfies
--   $$c\log k\ \le\ G(k)\ \le\ C\log k.$$
--
--   Differences from the source:
--   - encoding: Θ(log k) → ∃ c, C > 0, ∀ k ≥ 2, c·log k ≤ G(k) ≤ C·log k; reason: Θ is asymptotic; at k = 1, log 1 = 0 while G(1) ≥ 1, so the k = 1 term carries no information and two-sided bounds for k ≥ 2 are the standard reading
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Corollary 1, p. 7

import Mathlib
import Definitions.hex_fa.hex_30.Def_AnonPricingLarge_gapQR

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Corollary 1 (`Θ(log k)` without the large market assumption).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Corollary 1, p. 7:
"For any quasi-regular distribution over values, the worst case gap between the optimal revenue and uniform
pricing is `Θ(log k)`."

There are constants `0 < c` and `0 < C` such that, for every `k ≥ 2`, the worst case `G(k)` of `OPT_k/AP_k` over all
finite quasi-regular instances satisfies `c·log k ≤ G(k) ≤ C·log k`.

**Formalization Note.** `Θ(log k)` is read as two-sided bounds with absolute constants chosen before `k`, for
`k ≥ 2`: at `k = 1`, `log 1 = 0` while `G(1) ≥ 1`, so `Θ(log k)` is an asymptotic statement that says nothing at
`k = 1`. `log` is the natural logarithm. -/
theorem corollary_1 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ENNReal.ofReal (c * Real.log k) ≤ gapQR k ∧ gapQR k ≤ ENNReal.ofReal (C * Real.log k) := by sorry

end AnonPricingLarge
