-- Prove2me | Theorems.hex_5e.hex_96.Thm_ReputationExit_regime_no_deterrence_normal_normal
-- name    : ReputationExit.regime_no_deterrence_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:30:48.792562+00:00
-- url     : https://prove2.me/theorems/5e96338b-10f2-5a2c-ac5c-c110c738ff61
-- title:
--   Normal-normal game: without affordable deterrence at the mean, every $c^*\in c^*(0)$ has $\mu<\frac{1}{1+c^*}$
-- statement:
--   This is the "only if" half of the deterrence claim after Theorem 2 in Luo, *Reputation in the Shadow of Exit* (Section 5.2, p. 22): "the regime can only successfully deter rebellion if and only if they are, on average, able to deter rebellion at the risk-dominant level."
--
--   **Setting.** The game is the normal-normal regime-change game of footnote 21. Fix $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$. A dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$ and $w>0$. Let $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ be the set of limit lower Stackelberg actions (p. 21).
--
--   **Statement.** Suppose the regime cannot afford to deter at the mean, i.e.
--
--   $$
--   \text{for all } c\in[0,\bar c]:\qquad \frac{1}{1+c}\le\mu\ \Longrightarrow\ \kappa(c)\ge1 .
--   $$
--
--   Then $c^*(0)\neq\emptyset$, and every $c^*\in c^*(0)$ satisfies
--
--   $$
--   \mu<\frac{1}{1+c^*}.
--   $$
--
--   The conclusion holds for every prior variance $v>0$, not only for small ones.
--
--   Together with Theorem 2(2), this says the regime collapses with high probability whenever deterring rebellion at the risk-dominant level on average would cost at least the per-period survival benefit. It complements [the deterrence result](p2m:theorem/e2d7ff52-ed66-5c6a-b906-719afd6292e8), which places $c^*(0)$ in case (1) of Theorem 2 when some affordable action deters at the mean and the variance is small.
--
--   **Formalization Note** `G.cstarZero` is the platform's limsup set $c^*(0)$. The normal densities are `gaussianPDFReal mu v` and `gaussianPDFReal 0 w`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion after Theorem 2); c*(0) defined on p. 21; footnotes 21-22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("the regime can only successfully deter rebellion if ... they are, on average, able to deter rebellion at the risk-dominant level"), normal-normal game of footnote 21 with κ'(0) = 0: if no affordable action deters at the mean (every `c ∈ [0, c̄]` with `1/(1+c) ≤ μ` has `κ(c) ≥ 1`), then c*(0) is nonempty and every `c* ∈ c*(0)` satisfies `μ < 1/(1+c*)` (case (2) of Theorem 2), for every prior variance. -/
theorem regime_no_deterrence_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hnodet : ∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero.Nonempty ∧ ∀ c ∈ G.cstarZero, mu < 1 / (1 + c) := by sorry

end ReputationExit
