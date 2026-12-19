-- Prove2me | Theorems.hex_6b.hex_88.Thm_ReputationExit_deterrence_strength_threshold_normal_normal
-- name    : ReputationExit.deterrence_strength_threshold_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:22:25.462558+00:00
-- url     : https://prove2.me/theorems/6b881bd9-c570-5081-bf8e-396855c36112
-- title:
--   Normal-normal regime game: $c^*(0)$ deters iff $\mu>1/(1+\kappa^{-1}(1))$
-- statement:
--   An explicit strength threshold for deterrence in the regime game (Luo, *Reputation in the Shadow of Exit*, Section 5.2, p. 22; footnote 19).
--
--   **Setting.** This is the normal-normal regime game of footnote 21. Fix $\bar c_{\max}>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c_{\max}]$, with $\kappa(0)=0$, $\kappa(\bar c_{\max})>1$ and $\kappa'(0)=0$. The mean strength is $\mu\in(0,1)$, and the noise is $\mathcal N(0,w)$ with $w>0$. For a prior variance $\tau>0$, the regime strength is $\theta\sim\mathcal N(\mu,\tau)$, and $c^*_\tau(0)$ is the set of limit commitment actions.
--
--   **Statement.** There is a cost level $\bar c\in(0,\bar c_{\max})$ with $\kappa(\bar c)=1$ (unique, since $\kappa$ is strictly increasing), and there is $\bar\tau>0$ such that for every $\tau\in(0,\bar\tau)$,
--
--   $$
--   \Big(\forall c^*\in c^*_\tau(0):\ \frac{1}{1+c^*}<\mu\Big)\iff \mu>\frac{1}{1+\bar c}.
--   $$
--
--   The source states that the regime deters rebellion if and only if it can, on average, deter at the risk-dominant level with an affordable punishment ($\kappa(c)<1$, footnote 19). Since affordability means $c<\bar c$, this criterion reduces to the single inequality $\mu>1/(1+\bar c)$. A regime deters exactly when its mean strength exceeds the threshold $1/(1+\kappa^{-1}(1))$. Stronger regimes, and regimes with cheaper punishment (larger $\kappa^{-1}(1)$), deter.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion of Theorem 2); footnotes 18-19, p. 19; footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("the regime can only successfully deter rebellion if and only if they are, on average, able to deter rebellion at the risk-dominant level") and footnote 19 (restrict to κ(c) < 1), normal-normal game with κ'(0) = 0, in closed form: with c̄ ∈ (0, c_max) the cost level where κ(c̄) = 1, for all small prior variances every c* ∈ c*(0) deters at the mean iff μ > 1/(1+c̄). -/
theorem deterrence_strength_threshold_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (w : ℝ≥0) (hw : w ≠ 0) :
    ∃ cbar ∈ Set.Ioo 0 cmax, kappa cbar = 1 ∧
      ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame :=
          ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu τ.toNNReal, gaussianPDFReal 0 w⟩
        ((∀ c ∈ G.cstarZero, 1 / (1 + c) < mu) ↔ 1 / (1 + cbar) < mu) := by sorry

end ReputationExit
