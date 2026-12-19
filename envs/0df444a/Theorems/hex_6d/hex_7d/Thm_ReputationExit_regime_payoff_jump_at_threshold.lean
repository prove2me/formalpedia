-- Prove2me | Theorems.hex_6d.hex_7d.Thm_ReputationExit_regime_payoff_jump_at_threshold
-- name    : ReputationExit.regime_payoff_jump_at_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:26.612704+00:00
-- url     : https://prove2.me/theorems/6d7dc642-5db6-5779-822e-3c27c1d23239
-- title:
--   Normal-normal regime game: the Stackelberg payoff jumps at $\mu=1/(1+\kappa^{-1}(1))$
-- statement:
--   The regime's Stackelberg payoff jumps at an explicit strength threshold (Luo, *Reputation in the Shadow of Exit*, p. 4 and Section 5.2, p. 22).
--
--   **Setting.** This is the normal-normal regime game of footnote 21. Fix $\bar c_{\max}>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c_{\max}]$, with $\kappa(0)=0$ and $\kappa(\bar c_{\max})>1$. The noise is $\mathcal N(0,w)$ with $w>0$. For a mean strength $\mu\in(0,1)$, a prior variance $\tau>0$ and noise $\varsigma>0$, let $V^*_{\mu,\tau}(\varsigma)$ be the regime's lower Stackelberg payoff (undiscounted, $\delta=1$) with actions in $[0,\bar c_{\max}]$, where $\theta\sim\mathcal N(\mu,\tau)$.
--
--   **Statement.** There is $\bar c\in(0,\bar c_{\max})$ with $\kappa(\bar c)=1$ such that, writing $\bar\mu=\frac{1}{1+\bar c}$, the following hold for every $\mu\in(0,1)$:
--
--   1. if $\mu>\bar\mu$, then for every $M$ there is $\bar\tau>0$ such that for every $\tau\in(0,\bar\tau)$ there is $\varsigma_0>0$ with $V^*_{\mu,\tau}(\varsigma)>M$ for all $\varsigma\in(0,\varsigma_0)$;
--   2. if $\mu\le\bar\mu$, then for every $\varepsilon>0$ there is $\bar\tau>0$ such that for every $\tau\in(0,\bar\tau)$ there is $\varsigma_0>0$ with $V^*_{\mu,\tau}(\varsigma)<\varepsilon$ for all $\varsigma\in(0,\varsigma_0)$.
--
--   The limiting Stackelberg payoff is therefore discontinuous in mean strength at $\bar\mu=1/(1+\kappa^{-1}(1))$. Regimes with $\mu$ just above and just below $\bar\mu$ look alike ex ante, but in the limit of small variance and small noise one secures an arbitrarily large payoff and the other an arbitrarily small one. This is the jump in observed play at the risk-dominant threshold that the source uses to explain why similar regimes differ dramatically ex post.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 4 (Introduction: "observed equilibrium play jumps at the risk-dominant threshold"); Section 5.2, p. 22 (Theorem 2 discussion); footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 4 ("Since observed equilibrium play jumps at the risk-dominant threshold, my result sheds light on why seemingly ex-ante similar regimes can differ dramatically ex-post") and Section 5.2, p. 22, normal-normal game: with c̄ ∈ (0, c_max) the cost level where κ(c̄) = 1, the regime's lower Stackelberg payoff becomes arbitrarily large (as the prior variance and then the noise vanish) for every mean strength μ > 1/(1+c̄), and arbitrarily small for every μ ≤ 1/(1+c̄). -/
theorem regime_payoff_jump_at_threshold (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧ ∀ mu ∈ Set.Ioo (0 : ℝ) 1,
      (1 / (1 + cbar) < mu →
        ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
      (mu ≤ 1 / (1 + cbar) →
        ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
          let G : RegimeGame :=
            ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
          ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by sorry

end ReputationExit
