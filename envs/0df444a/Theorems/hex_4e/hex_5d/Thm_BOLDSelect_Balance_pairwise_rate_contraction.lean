-- Prove2me | Theorems.hex_4e.hex_5d.Thm_BOLDSelect_Balance_pairwise_rate_contraction
-- name    : BOLDSelect.Balance.pairwise_rate_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:18:12.325206+00:00
-- url     : https://prove2.me/theorems/4e5d9c5a-bc54-5f86-81f0-f6bb374d4886
-- title:
--   Contraction: $\inf_{u_1\le u_2}\alpha_1I_x(u_1)+\alpha_2I_y(u_2)=\inf_{u\in[q,p]}$ (eq. (4))
-- statement:
--   **Contraction to the segment between the means: the form (4) of the pairwise rate.**
--
--   Let $F_x(p)$ and $F_y(q)$ be probability distributions on $\mathbb R$ with finite means $p$ and $q$, where $q\le p$. Let
--   $$I_x(u;p)=\sup_\gamma\big(\gamma u-\log\mathbb E\,e^{\gamma W_x}\big)$$
--   be the Fenchel–Legendre rate function of $F_x(p)$, and define $I_y(u;q)$ in the same way. Let $\alpha_1,\alpha_2\ge0$. Then, in $[-\infty,\infty]$,
--   $$\inf_{u_1\le u_2}\Big(\alpha_1I_x(u_1;p)+\alpha_2I_y(u_2;q)\Big)=\inf_{u\in[q,p]}\Big(\alpha_1I_x(u;p)+\alpha_2I_y(u;q)\Big).$$
--
--   The left side is the large-deviations rate of the event $\{\theta^n_{x^*}\le\theta^n_x\}$: the pair of sample means $(\theta^n_{x^*},\theta^n_x)$ has rate function $\alpha_{x^*}I_{x^*}(u_1;\mu_{x^*})+\alpha_xI_x(u_2;\mu_x)$, by the Gärtner–Ellis step `pairwise_cumulant_legendre`, and the event corresponds to the closed set $\{u_1\le u_2\}$. The right side is the expression (4) of the paper with $p=\mu_{x^*}$ and $q=\mu_x$. The theorem shows that the infimum may be restricted to the diagonal $u_1=u_2$ and to the segment $[\mu_x,\mu_{x^*}]$, which is the form in which (4) is stated.
--
--   The proof uses only the fact, from Jensen's inequality, that each rate function vanishes at its mean, is nonincreasing to the left of the mean and nondecreasing to the right. No moment-generating-function domain assumption is needed.
--
--   **Formalization Note.** `rateI Fam x u p` is $I_x(u;p)$ computed for the law `Fam x p`, as an extended real. The hypotheses that `Fam x p` and `Fam y q` are probability measures with integrable identity and means $p$ and $q$ express "$F_x$ has mean $p$".
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eq. (4): Γ_x(α_{x*}, α_x; μ) = inf_{u ∈ [μ_x, μ_{x*}]} α_{x*} I_{x*}(u; μ_{x*}) + α_x I_x(u; μ_x), obtained from the Gärtner–Ellis rate of the pair of sample means on the event θ_{x*} ≤ θ_x.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_rate_contraction {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x y : Fin M) (p q : ℝ)
    (hqp : q ≤ p)
    (hPx : IsProbabilityMeasure (Fam x p)) (hix : Integrable id (Fam x p))
    (hmx : ∫ t, t ∂(Fam x p) = p)
    (hPy : IsProbabilityMeasure (Fam y q)) (hiy : Integrable id (Fam y q))
    (hmy : ∫ t, t ∂(Fam y q) = q)
    (α₁ α₂ : ℝ) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) :
    ⨅ (u : ℝ × ℝ) (_ : u.1 ≤ u.2),
        (α₁ : EReal) * rateI Fam x u.1 p + (α₂ : EReal) * rateI Fam y u.2 q =
      ⨅ u ∈ Set.Icc q p, (α₁ : EReal) * rateI Fam x u p + (α₂ : EReal) * rateI Fam y u q := by sorry

end BOLDSelect.Balance
