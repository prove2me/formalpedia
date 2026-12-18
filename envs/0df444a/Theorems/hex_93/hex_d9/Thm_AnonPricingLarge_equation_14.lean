-- Prove2me | Theorems.hex_93.hex_d9.Thm_AnonPricingLarge_equation_14
-- name    : AnonPricingLarge.equation_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:16:42.146721+00:00
-- url     : https://prove2.me/theorems/93d9f7f6-aec0-5601-be3e-a3f2277e12b8
-- title:
--   Equation (14) — $\rho(k)\le\rho(1)=2+\int_1^\infty(1-e^{-Q^*_1})\approx2.4762$, with the $k=1$ formulas
-- statement:
--   **Equation (14).** (i) $\rho(k)\le\rho(1)$ for every $k\ge1$. (ii) For every $x>1$: $D^*_1(x)=1-\frac1x$; $R^*_1(x)=-x\ln(1-\frac1x)=\sum_{t\ge1}\frac1t x^{-(t-1)}$; $Q^*_1(x)=\sum_{t\ge1}\frac{t-1}{t^2}x^{-t}$. (iii) $\rho(1)=V_1=2+\int_1^\infty(1-e^{-Q^*_1(x)})\,dx$. (iv) $2.47615\le V_1<2.47625$, i.e. $V_1\approx2.4762$.
--
--   Differences from the source:
--   - reading: 'the worst case instance F*' of Sections 3.3–3.4, described only by its first-order statistic (7), with R, Q, α, β, EAR(F*), OPT(F*) derived from it → explicit functions: λ*_k(x) solving E[min(Poisson(λ), k)] = 1/x (that is (7) with D_1 = e^{−λ}), D*_k = e^{−λ*_k}, R*_k(x) = x·λ*_k(x) (1), Q*_k from (2), α_k = Q*_k^{−1}(k), β_k = D*_k^{−1}(e^{−k}), EAR*_k = R*_k(α_k); OPT(F*(k)) is ρ(k); reason: the paper never constructs F* as an instance; these are its own defining equations (1), (2), (7)–(9), and OPT(F*) is, under AP = 1, the large-market worst-case ratio
--   - encoding: (2): Q(x) = ∫_x^∞ −R'(z)/z dz → Q*_k(x) = λ*_k(x) − ∫_x^∞ λ*_k(z)/z dz; reason: (2) integrated by parts (R = z·λ*, λ* → 0 at ∞), exactly as the paper does on p. 18 for k = 2; it avoids Lean's deriv = 0 junk value
--   - reading: OPT(F*(1)) ≈ 2.4762 → 2.47615 ≤ V_1 < 2.47625; reason: the rounding interval of the printed four-decimal value
--   - encoding: the k = 1 formulas, for x ≥ 1/k = 1; series indexed from t = 1 → stated for x > 1; series indexed by s = t − 1 ≥ 0 (HasSum); reason: at x = 1, D_1 = 0 and λ* = +∞, where the formulas are limits; reindexing changes no term
--   - reading: the large market assumption 'in the limit of ε → 0' (pp. 6–7) → ρ(k) = inf over ε ∈ (0, 1] of the supremum of OPT/AP over ε-large instances; reason: an ε-large market is ε'-large for ε' ≥ ε, so the supremum is non-decreasing in ε and its limit as ε → 0⁺ is the infimum
--   - encoding: max_F OPT(F)/AP(F), AP(F) = max_p AP(p,F), OPT(F) = max over IC, IR mechanisms → suprema in [0, ∞] (ℝ≥0∞); the ratio is the ℝ≥0∞ quotient; reason: Lean convention for a maximum that need not be attained; same value whenever the maximum exists
--   - encoding: the ratio OPT(F)/AP(F) over every instance → only instances with 0 < AP(F) and OPT(F) < ∞ enter the ratio; reason: nondegeneracy: the ratio is undefined when AP(F) = 0 (all values 0) and is ∞/∞ when OPT(F) = ∞
--   - reading: Definition 2: φ^CE(v) = E[φ(v̂) | v̂ ≤ v] weakly increasing, φ(v) = v − (1 − F(v))/f(v) (needs a density) → published QuerySampleRev.Supplement.IsQuasiRegular: p ↦ (Pr[v ≥ p]⁻¹ − 1)/p non-decreasing on p > 0 (+∞ where Pr[v ≥ p] = 0); reason: for a law with a density φ^CE(v) = −v(1 − F(v))/F(v), so the two conditions coincide; the density-free form also covers the paper's triangular laws, which have an atom and which the paper treats as (quasi-)regular (p. 8)
--   - encoding: monopoly revenue R_i(q*_i) = max_q q·v_i(q) (Definition 3) → QuerySampleRev.rStar (F_i) = sup_{p ≥ 0} p·Pr[v_i ≥ p]; reason: the maximum of the revenue curve equals the supremum of price revenues for a value law; the supremum also gives r* for Tri with q* = 0, whose maximum is not attained (footnote 2)
--   - encoding: n agents with independent values v_i ∈ ℝ_+, v_i ∼ F_i; revelation mechanisms x : ℝ^n → [0,1]^n, Σ_i x_i ≤ k, p : ℝ^n → ℝ^n with interim IC and IR for any values v_i, v'_i → agents Fin n; F_i : ProbabilityMeasure ℝ with no mass on (−∞, 0); measurable mechanisms with integrable payments; IC and IR for all values v_i, v'_i ≥ 0, interim expectations as integrals over the product prior; reason: Lean conventions under which the paper's expectations exist; values are in ℝ_+ by the model (p. 4)
--   - reading: take-it-or-leave-it offers at price p (p. 5); acceptance at a tie not specified → an agent buys iff v_i ≥ price; reason: matches the quantile convention q(v) = Pr[z ≥ v] (p. 5) and makes a triangular atom sell at its monopoly price; AP(F) and SPP(F) are suprema and are unaffected
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, equation (14) and Case k = 1, p. 17

import Mathlib
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_f6.hex_30.Def_AnonPricingLarge_DStar
import Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
import Definitions.hex_5b.hex_2f.Def_AnonPricingLarge_QStar
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnonPricingLarge

/-- **Equation (14) (universal upper bound, worst at `k = 1`).** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Section 3.4, equation (14),
p. 17: "we will show that `OPT(F*(k)) ≤ OPT(F*(1)) ≈ 2.4762`, `∀ k ∈ ℕ_{≥1}`", with, for `k = 1`: "`D_1(x) = 1 − 1/x`,
`R(x) = −x ln(1 − 1/x) = Σ_{t=1}^{+∞} (1/t)·x^{−(t−1)}`, `Q(x) = ∫_x^{+∞} (−R'(z))/z dz = Σ_{t=1}^{+∞} ((t−1)/t²) x^{−t}`", and
"`OPT(F*(1)) = ∫_0^{+∞} (1 − Φ_1(x)) dx + R(+∞) = 2 + ∫_1^{+∞} (1 − e^{−Q(x)}) dx ≈ 2.4762`" (p. 17).

Clauses: `ρ(k) ≤ ρ(1)` for every `k ≥ 1`; for every `x > 1`, `D*_1(x) = 1 − 1/x`, `R*_1(x) = −x ln(1 − 1/x)`, the series
`Σ_{t≥1} x^{−(t−1)}/t` sums to `R*_1(x)` and `Σ_{t≥1} (t−1)/t² · x^{−t}` sums to `Q*_1(x)`; `ρ(1) = V_1 = 2 + ∫_1^∞ (1 − e^{−Q*_1})`;
and `2.47615 ≤ V_1 < 2.47625`.

**Formalization Note.** `OPT(F*(k))` is read as `ρ(k)`. The series are indexed from `s = t − 1 = 0`. The `k = 1`
formulas are stated for `x > 1` (at `x = 1 = 1/k`, `D_1 = 0` and `λ* = +∞`). "`≈ 2.4762`" is read as the rounding
interval `[2.47615, 2.47625)`. The values for `k = 2, 3, 4` and the `k ≥ 5` bound are steps of the proof. -/
theorem equation_14 :
    (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧
    (∀ x : ℝ, 1 < x → DStar 1 x = 1 - 1 / x) ∧
    (∀ x : ℝ, 1 < x → RStar 1 x = -x * Real.log (1 - 1 / x)) ∧
    (∀ x : ℝ, 1 < x → HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1) * x ^ (-(s : ℤ))) (RStar 1 x)) ∧
    (∀ x : ℝ, 1 < x →
      HasSum (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1) ^ 2 * x ^ (-((s : ℤ) + 1))) (QStar 1 x)) ∧
    rho 1 = ENNReal.ofReal V1 ∧
    2.47615 ≤ V1 ∧ V1 < 2.47625 := by sorry

end AnonPricingLarge
