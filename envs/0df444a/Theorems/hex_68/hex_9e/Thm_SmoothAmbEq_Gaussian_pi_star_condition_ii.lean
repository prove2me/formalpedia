-- Prove2me | Theorems.hex_68.hex_9e.Thm_SmoothAmbEq_Gaussian_pi_star_condition_ii
-- name    : SmoothAmbEq.Gaussian.pi_star_condition_ii
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:26:17.025207+00:00
-- url     : https://prove2.me/theorems/689ef13e-b6c0-5879-af15-c49fb63fca68
-- title:
--   Appendix G, p. 39 — π* of (5.12) satisfies condition (ii) of Definition 5.1 (moment bounds (5.4)–(5.5))
-- statement:
--   Consider the Gaussian-prior model of §5: under the inside system with hypothetical drift $z\in\mathbb R$, wealth and posterior mean evolve as
--   $$dX_s=\big[rX_s+\pi(s,X_s,\beta^z_s)(z-r)\big]\,ds+\pi(s,X_s,\beta^z_s)\,\sigma\,dW_s,\qquad d\beta^z_s=\frac{\zeta(s)}{\sigma^2}(z-\beta^z_s)\,ds+\frac{\zeta(s)}{\sigma}\,dW_s ,$$
--   where $\zeta(s)=\sigma^2\sigma_0^2/(\sigma^2+s\sigma_0^2)$ is the posterior variance. Assume $\alpha>\max\{\alpha^*,1-0.5\sigma_0^{-2}\sigma^2T^{-1}\}$, and let $(m_1,\dots,m_6)$ solve (5.10) on $[0,T]$ with $\zeta(t)^{-1}-\alpha m_3(t)>0$. Let
--   $$\pi^*(t,x,\beta)=\frac{e^{-r(T-t)}}{k\sigma^2}\big\{a_1(t,m_2(t),m_3(t))+\zeta(t)m_1(t)\big\}(\beta-r)\qquad(5.12).$$
--
--   Then $\pi^*$ satisfies condition (ii) of Definition 5.1: for every $(t,x,\beta)\in[0,T)\times\mathbb R^2$, every $\epsilon>0$ and every $\rho>2$ there are constants $\delta>2$, $\tilde t\in(t,T)$ and $C>0$ such that for every $z\in\mathbb R$, every strong solution $X$ of the wealth equation under $\pi^*$ started at $X_t=x$, $\beta^z_t=\beta$, and every $s\in[t,\tilde t]$,
--   $$\mathbf E\Big[e^{-\delta k e^{r(T-s)}X_s}\Big]\le Ce^{\epsilon z^2}\quad(5.4),\qquad \mathbf E\Big[|\pi^*(s,X_s,\beta^z_s)|^{\rho}\Big]\le Ce^{\epsilon z^2}\quad(5.5).$$
--
--   Together with condition (i) this shows that $\pi^*$ is admissible, which the paper asserts at the start of Appendix G ("Obvious, $\pi^*$ is admissible, by Proposition 5.2"). Proposition 5.2 derives (5.4) and (5.5) for any strategy with the growth bound (5.6); $\pi^*$ has linear growth in $\beta$ and does not depend on wealth, so the wealth is an explicit Gaussian functional and the bounds follow from the exponential moment estimates of Lemma C.1.
--
--   **Formalization Note** Condition (ii) is the predicate `AdmissibleII` of the mission's InsideSystem definition; the expectations are lower Lebesgue integrals of `ENNReal.ofReal` of the integrands, and the bound is required for every wealth process satisfying `IsInsideWealth`. The hypotheses are those of Theorem 5.5, in whose proof the claim is made.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 39, Appendix G ("Obvious, π* is admissible, by Proposition 5.2"), together with p. 15, Definition 5.1 (ii), (5.4), (5.5), and Lemma C.1, p. 25

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Appendix G, p. 39 (used in "Obvious, π* is admissible, by Proposition 5.2"): under the
hypotheses of Theorem 5.5, the feedback strategy `π*` of (5.12) satisfies condition (ii) of
Definition 5.1: the moment bounds (5.4) and (5.5) hold for the wealth it generates. -/
theorem pi_star_condition_ii (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) :
    AdmissibleII M P W (piStar M c) := by sorry

end SmoothAmbEq.Gaussian
