-- Prove2me | Theorems.hex_a0.hex_4b.Thm_AnonPricingLarge_equation_13
-- name    : AnonPricingLarge.equation_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:15:50.973489+00:00
-- url     : https://prove2.me/theorems/a04bea7f-1fc8-57ab-b247-8cb1605b5628
-- title:
--   Equation (13) — $\rho(k)\le\mathrm{EAR}^*_k\le2k\beta_k=\frac2{1-k^k/(k!e^k)}\le\frac2{1-1/\sqrt{2\pi k}}$
-- statement:
--   **Equation (13), with the link (11) it combines.** For every $k\ge1$,
--   $$\rho(k)\ \le\ \mathrm{EAR}^*_k,\qquad \mathrm{EAR}^*_k\ \le\ 2k\beta_k\ \ \text{(equation (11))},\qquad \mathrm{EAR}^*_k\ \le\ \frac{2}{1-k^k/(k!\,e^k)}\ \le\ \frac{2}{1-1/\sqrt{2\pi k}},$$
--   where $\rho(k)$ is the large-market worst-case ratio of $\mathrm{OPT}$ to $\mathrm{AP}$ over quasi-regular instances, $\mathrm{EAR}^*_k=R^*_k(\alpha_k)$ is the ex ante relaxation of the worst case and $\beta_k=D^{*-1}_k(e^{-k})$ is the point of equation (9).
--
--   Differences from the source:
--   - reading: 'the worst case instance F*' of Sections 3.3–3.4, described only by its first-order statistic (7), with R, Q, α, β, EAR(F*), OPT(F*) derived from it → explicit functions: λ*_k(x) solving E[min(Poisson(λ), k)] = 1/x (that is (7) with D_1 = e^{−λ}), D*_k = e^{−λ*_k}, R*_k(x) = x·λ*_k(x) (1), Q*_k from (2), α_k = Q*_k^{−1}(k), β_k = D*_k^{−1}(e^{−k}), EAR*_k = R*_k(α_k); OPT(F*(k)) is ρ(k); reason: the paper never constructs F* as an instance; these are its own defining equations (1), (2), (7)–(9), and OPT(F*) is, under AP = 1, the large-market worst-case ratio
--   - encoding: (2): Q(x) = ∫_x^∞ −R'(z)/z dz → Q*_k(x) = λ*_k(x) − ∫_x^∞ λ*_k(z)/z dz; reason: (2) integrated by parts (R = z·λ*, λ* → 0 at ∞), exactly as the paper does on p. 18 for k = 2; it avoids Lean's deriv = 0 junk value
--   - reading: the large market assumption 'in the limit of ε → 0' (pp. 6–7) → ρ(k) = inf over ε ∈ (0, 1] of the supremum of OPT/AP over ε-large instances; reason: an ε-large market is ε'-large for ε' ≥ ε, so the supremum is non-decreasing in ε and its limit as ε → 0⁺ is the infimum
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, equation (13), p. 17

import Mathlib
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Equation (13) (asymptotic upper bound).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.3, equation (13), p. 17: "Combining
Equations (11) and (12), we have `OPT(F*) ≤ EAR(F*) ≤ 2/(1 − k^k/(k!·e^k)) ≤ 2/(1 − 1/√(2πk))`."

For every `k ≥ 1`: `ρ(k) ≤ EAR*_k`, `EAR*_k ≤ 2kβ_k` (equation (11), p. 16: "`EAR(F*) = R(α) ≤ kβ + R(β) = 2kβ`"),
`EAR*_k ≤ 2/(1 − k^k/(k!·e^k))`, and `2/(1 − k^k/(k!·e^k)) ≤ 2/(1 − 1/√(2πk))`.

**Formalization Note.** `OPT(F*)`, the optimal revenue of the worst case under `AP = 1`, is read as `ρ(k)`, and
`EAR(F*) = R(α)` as `earStar k = R*_k(α_k)`, both built from the first-order statistic (7). The first link carries the
paper's whole reduction (Proposition 2, Proposition 3, Lemma 5, `EAR ≥ OPT`). -/
theorem equation_13 (k : ℕ) (hk : 1 ≤ k) :
    rho k ≤ ENNReal.ofReal (earStar k) ∧
    earStar k ≤ 2 * (k : ℝ) * betaStar k ∧
    earStar k ≤ 2 / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ∧
    2 / (1 - (k : ℝ) ^ k / ((Nat.factorial k : ℝ) * Real.exp k)) ≤
      2 / (1 - 1 / Real.sqrt (2 * Real.pi * k)) := by sorry

end AnonPricingLarge
