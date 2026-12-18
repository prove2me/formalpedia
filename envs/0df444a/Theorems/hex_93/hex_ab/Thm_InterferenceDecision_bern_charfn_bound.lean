-- Prove2me | Theorems.hex_93.hex_ab.Thm_InterferenceDecision_bern_charfn_bound
-- name    : InterferenceDecision.bern_charfn_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:38.966585+00:00
-- url     : https://prove2.me/theorems/93ab57a6-145c-5749-b8ba-5d81ff57d061
-- title:
--   Uniform characteristic-function bound for weighted Bernoulli sums
-- statement:
--   Let $0<a<1$ and $t\in\mathbb R$. There is a constant $C$ such that for every $N\ge1$ and all weights $c_1,\dots,c_N$ with $|c_i|\le1$, if $Z_1,\dots,Z_N$ are i.i.d. Bernoulli$(a)$, then
--
--   $$\Big|\,\mathbb E\exp\Big(it\,\frac{1}{\sqrt N}\sum_{i}(Z_i-a)c_i\Big)-\exp\Big(-\frac{t^2a(1-a)}{2}\cdot\frac1N\sum_i c_i^2\Big)\Big|\le\frac{C}{\sqrt N}.$$
--
--   The bound is uniform in the weights. In an A/A experiment the assignments are independent of the observations, so conditioning on the observations turns $\sqrt N\,\widehat{GTE}_N$ into such a weighted Bernoulli sum; this gives its asymptotic normality.
-- source:
--   Lindeberg–Lyapunov CLT for triangular arrays (e.g. Billingsley, Probability and Measure, Theorem 27.3); used for (20) in Theorem 4.2 of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Uniform Berry–Esseen-type bound for the characteristic function of a weighted Bernoulli sum: for
`Z_i` i.i.d. Bernoulli(`a`) and weights `|c_i| ≤ 1`,
`|E exp(i t ∑_i (Z_i − a) c_i / √N) − exp(−t² a(1−a) (∑_i c_i²/N) / 2)| ≤ C_t / √N`. -/
theorem bern_charfn_bound (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ c : Fin N → ℝ, (∀ i, |c i| ≤ 1) →
      ‖∑ ζ : Fin N → Bool, (bernWeight a ζ : ℂ) *
          Complex.exp (((t * ((∑ i, (zr (ζ i) - a) * c i) / Real.sqrt N) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(t ^ 2 * (a * (1 - a)) * ((∑ i, c i ^ 2) / N)) / 2 : ℝ) : ℂ))‖ ≤
        C / Real.sqrt N := by sorry

end InterferenceDecision
