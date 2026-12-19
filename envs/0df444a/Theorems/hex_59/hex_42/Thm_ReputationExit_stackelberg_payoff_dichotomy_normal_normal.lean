-- Prove2me | Theorems.hex_59.hex_42.Thm_ReputationExit_stackelberg_payoff_dichotomy_normal_normal
-- name    : ReputationExit.stackelberg_payoff_dichotomy_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:20:00.879525+00:00
-- url     : https://prove2.me/theorems/5942e97d-4892-511e-83ec-1456aea64933
-- title:
--   Normal-normal game: the regime's Stackelberg payoff explodes with affordable deterrence at the mean and vanishes without it
-- statement:
--   This formalizes the "stark difference" in the regime's Stackelberg payoff that Luo, *Reputation in the Shadow of Exit*, draws from Theorem 2 (Section 5.2, p. 22). It is stated for the normal-normal game of footnote 21.
--
--   **Setting.** Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$ and $\kappa(\bar c)>1$. The regime strength is $\theta\sim\mathcal N(\mu,\tau)$ with $\mu\in(0,1)$, and signals are $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. In the $\varsigma$-game with action set $[0,\bar c]$ and $\delta=1$, the regime's lower Stackelberg payoff is
--
--   $$
--   V^*_\tau(\varsigma)=\sup_{c\in[0,\bar c]}\ \inf_{\pi\in N(c)}\frac{f(\pi)\,(1-\kappa(c))}{1-f(\pi)},
--   $$
--
--   where $N(c)$ is the set of dissident equilibria under commitment $c$ and $f(\pi)$ is the regime's survival probability.
--
--   **Statement.**
--
--   1. **Affordable deterrence.** Suppose some $c_1\in[0,\bar c]$ has $\frac1{1+c_1}<\mu$ and $\kappa(c_1)<1$. Then for every $M$ there is $\bar\tau>0$ such that, for every $\tau\in(0,\bar\tau)$, there is $\varsigma_0>0$ with
--   $$
--   V^*_\tau(\varsigma)>M\qquad\text{for all }\varsigma\in(0,\varsigma_0).
--   $$
--   2. **No affordable deterrence.** Suppose instead that every $c\in[0,\bar c]$ with $\frac1{1+c}\le\mu$ has $\kappa(c)\ge1$. Then for every $\varepsilon>0$ there is $\bar\tau>0$ such that, for every $\tau\in(0,\bar\tau)$, there is $\varsigma_0>0$ with
--   $$
--   V^*_\tau(\varsigma)<\varepsilon\qquad\text{for all }\varsigma\in(0,\varsigma_0).
--   $$
--
--   So if the regime can afford to deter rebellion at the risk-dominant level on average, its commitment value explodes, because it survives almost surely in every period. If it cannot, its commitment value vanishes, because it is overthrown almost immediately. This is the payoff counterpart of the two cases of Theorem 2.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion of Theorem 2: stark difference in the Stackelberg payoff); footnote 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("Theorem 2 highlights a stark difference between the regime's Stackelberg payoff depending on where their average regime strength [lies]"), normal-normal game of footnote 21: as the prior variance τ and then the noise ς vanish, the regime's lower Stackelberg payoff (δ = 1) becomes arbitrarily large if some affordable action deters at the mean, and arbitrarily small if none does. -/
theorem stackelberg_payoff_dichotomy_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by sorry

end ReputationExit
