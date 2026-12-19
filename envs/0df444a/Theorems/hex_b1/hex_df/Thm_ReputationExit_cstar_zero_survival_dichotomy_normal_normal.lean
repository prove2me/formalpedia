-- Prove2me | Theorems.hex_b1.hex_df.Thm_ReputationExit_cstar_zero_survival_dichotomy_normal_normal
-- name    : ReputationExit.cstar_zero_survival_dichotomy_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:32:09.46571+00:00
-- url     : https://prove2.me/theorems/b1df144e-1fe8-52a9-a7d9-1e8c08284cf5
-- title:
--   Normal-normal regime game: survival under $c^*(0)$ tends to 1 above $\mu=1/(1+\kappa^{-1}(1))$ and to 0 below
-- statement:
--   Survival of the committed regime is near-certain above the strength threshold and near-impossible below it (Luo, *Reputation in the Shadow of Exit*, p. 4 and Section 5.2, p. 22).
--
--   **Setting.** This is the normal-normal regime game of footnote 21. Fix $\bar c_{\max}>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c_{\max}]$, with $\kappa(0)=0$, $\kappa(\bar c_{\max})>1$ and $\kappa'(0)=0$. The mean strength is $\mu\in(0,1)$, and the noise is $\mathcal N(0,w)$ with $w>0$. For a prior variance $\tau>0$, the strength is $\theta\sim\mathcal N(\mu,\tau)$, $c^*_\tau(0)$ is the set of limit commitment actions, and
--
--   $$
--   S_\tau(c)=P\Big(\theta\ge\frac1{1+c}\Big)
--   $$
--
--   is the limit survival probability under commitment to $c$.
--
--   **Statement.** There is $\bar c\in(0,\bar c_{\max})$ with $\kappa(\bar c)=1$ such that:
--
--   1. if $\mu>\frac1{1+\bar c}$, then for every $\varepsilon>0$ there is $\bar\tau>0$ such that for all $\tau\in(0,\bar\tau)$, $c^*_\tau(0)\neq\emptyset$ and $S_\tau(c^*)>1-\varepsilon$ for every $c^*\in c^*_\tau(0)$;
--   2. if $\mu<\frac1{1+\bar c}$, then for every $\varepsilon>0$ there is $\bar\tau>0$ such that for all $\tau\in(0,\bar\tau)$, $c^*_\tau(0)\neq\emptyset$ and $S_\tau(c^*)<\varepsilon$ for every $c^*\in c^*_\tau(0)$.
--
--   The expected lifetime $1/(1-S_\tau(c^*))$ of a regime committed to its limit Stackelberg punishment therefore diverges above the threshold $1/(1+\kappa^{-1}(1))$ and shrinks to one period below it. This is the source's claim that similar regimes on either side of the risk-dominant threshold differ dramatically in length of survival.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, p. 4 (Introduction: "length of survival"); Section 5.2, pp. 21-22 (c*(0), Theorem 2); footnotes 19 and 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 4 ("regimes can differ dramatically ex-post in ... (2) length of survival") and Section 5.2, p. 22 (Theorem 2), normal-normal game with κ'(0) = 0: with c̄ ∈ (0, c_max) the cost level where κ(c̄) = 1, as the prior variance vanishes the limit survival probability P(θ ≥ 1/(1+c*)) of every c* ∈ c*(0) tends to 1 if μ > 1/(1+c̄) and to 0 if μ < 1/(1+c̄); c*(0) is nonempty throughout. -/
theorem cstar_zero_survival_dichotomy_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧
      (1 / (1 + cbar) < mu → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, 1 - ε < ∫ θ in Set.Ici (1 / (1 + c)), G.p θ) ∧
      (mu < 1 / (1 + cbar) → ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        G.cstarZero.Nonempty ∧
          ∀ c ∈ G.cstarZero, ∫ θ in Set.Ici (1 / (1 + c)), G.p θ < ε) := by sorry

end ReputationExit
