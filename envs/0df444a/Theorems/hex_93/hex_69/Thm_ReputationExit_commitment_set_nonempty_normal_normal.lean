-- Prove2me | Theorems.hex_93.hex_69.Thm_ReputationExit_commitment_set_nonempty_normal_normal
-- name    : ReputationExit.commitment_set_nonempty_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:03:20.172092+00:00
-- url     : https://prove2.me/theorems/9369f4a3-9a3b-505a-acd4-3eaaafc5350a
-- title:
--   Lower Stackelberg actions exist at small noise in the normal-normal game, so $c^*(0)\neq\emptyset$
-- statement:
--   This proves, in the normal-normal game, the existence claim on p. 21 of Luo, *Reputation in the Shadow of Exit*: "That $c^*(0)$ is nonempty follows from a compactness argument, noting $c^*(\varsigma)$ is well-defined and nonempty for each $\varsigma$ and hence so must $c^*(0)$."
--
--   **Setting.** Fix the action bound $\bar c>0$ and a cost $\kappa$ that is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$, and $\kappa'(0)=0$ (the regularity condition of footnote 22). The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$, and a dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$, $w>0$. For a noise level $\varsigma$, $c^*(\varsigma)\subseteq[0,\bar c]$ is the set of lower Stackelberg actions, i.e. the maximizers of
--   $$
--   V_\varsigma(c)=\min_{\alpha\in N(c)}\frac{f(\alpha)\,(1-\kappa(c))}{1-f(\alpha)},\qquad c\in[0,\bar c],
--   $$
--   where $N(c)$ is the dissidents' Nash set and $f(\alpha)$ the survival probability.
--
--   **Statement.**
--
--   1. There is $\varsigma_0>0$ such that $c^*(\varsigma)\neq\emptyset$ for every $\varsigma\in(0,\varsigma_0)$.
--   2. Consequently $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ is nonempty.
--
--   The maximum defining $V_*$ is therefore attained at all small noise levels, and Theorem 2, whose hypothesis is $c^*\in c^*(0)$, applies to at least one commitment action in this model.
--
--   **Formalization Note** `G.commitmentSet ς` is $c^*(\varsigma)$ for the game on $C=[0,\bar c]$ at discount $\delta=1$, and `G.cstarZero` is the limsup set $c^*(0)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (definition and nonemptiness of c*(0)); footnote 21, p. 20; footnote 22, p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 21: "c*(ς) is well-defined and nonempty for each ς and hence so must c*(0)", proved for the normal-normal game of footnote 21 with a cost satisfying κ'(0) = 0 (footnote 22) and all small noise levels. -/
theorem commitment_set_nonempty_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    (∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty) ∧
      G.cstarZero.Nonempty := by sorry

end ReputationExit
