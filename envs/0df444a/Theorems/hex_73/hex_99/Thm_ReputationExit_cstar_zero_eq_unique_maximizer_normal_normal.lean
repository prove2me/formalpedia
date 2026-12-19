-- Prove2me | Theorems.hex_73.hex_99.Thm_ReputationExit_cstar_zero_eq_unique_maximizer_normal_normal
-- name    : ReputationExit.cstar_zero_eq_unique_maximizer_normal_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:25:14.091869+00:00
-- url     : https://prove2.me/theorems/739953f7-0fd7-5bc4-92be-a69b61e41767
-- title:
--   Normal-normal game: $c^*(0)=\{\hat c\}$ when the limit value $W$ has a unique maximizer $\hat c$
-- statement:
--   This computes the set $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ from Section 5.2 of Luo, *Reputation in the Shadow of Exit* (p. 21) in the normal-normal game. Theorem 2 is stated for the commitment actions in this set.
--
--   **Setting.** Fix the action bound $\bar c>0$ and a cost $\kappa$: continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$, and $\kappa'(0)=0$. The regime strength is $\theta\sim\mathcal N(\mu,v)$ with $\mu\in(0,1)$ and $v>0$, and a dissident's signal is $x=\theta+\varsigma\varepsilon$ with $\varepsilon\sim\mathcal N(0,w)$, $w>0$. Define the limit commitment value
--   $$
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)},\qquad S(c)=P\Big(\theta\ge\frac1{1+c}\Big).
--   $$
--
--   **Statement.** If $\hat c\in[0,\bar c]$ is the unique maximizer of $W$ on $[0,\bar c]$, i.e. $W(c)<W(\hat c)$ for every $c\in[0,\bar c]$ with $c\neq\hat c$, then
--   $$
--   c^*(0)=\{\hat c\}.
--   $$
--
--   Thus the commitment action in Theorem 2 is pinned down by an explicit one-dimensional optimization over the primitives $(\mu,v,\kappa)$. For instance, the case distinction of Theorem 2 becomes the comparison of $\frac1{1+\hat c}$ with $\mu$.
--
--   **Formalization Note** $S(c)$ is written as `∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ`, and `G.cstarZero` is the platform's limsup set $c^*(0)$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (definition of c*(0)); footnote 21, p. 20; footnote 22, p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, p. 21: in the normal-normal game with κ'(0) = 0, if the limit commitment value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = P(θ ≥ 1/(1+c))`, has a unique maximizer `ĉ` on `[0, c̄]`, then `c*(0) = {ĉ}`. -/
theorem cstar_zero_eq_unique_maximizer_normal_normal (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hκ' : HasDerivAt kappa 0 0)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0)
    (chat : ℝ) (hchat : chat ∈ Set.Icc 0 cmax)
    (hmax : ∀ c ∈ Set.Icc 0 cmax, c ≠ chat →
      (∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ) * (1 - kappa c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), gaussianPDFReal mu v θ) <
        (∫ θ in Set.Ici (1 / (1 + chat)), gaussianPDFReal mu v θ) * (1 - kappa chat) /
          (1 - ∫ θ in Set.Ici (1 / (1 + chat)), gaussianPDFReal mu v θ)) :
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, gaussianPDFReal mu v, gaussianPDFReal 0 w⟩
    G.cstarZero = {chat} := by sorry

end ReputationExit
