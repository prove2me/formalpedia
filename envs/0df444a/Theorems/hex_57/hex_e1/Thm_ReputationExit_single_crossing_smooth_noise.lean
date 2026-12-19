-- Prove2me | Theorems.hex_57.hex_e1.Thm_ReputationExit_single_crossing_smooth_noise
-- name    : ReputationExit.single_crossing_smooth_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:25:00.21471+00:00
-- url     : https://prove2.me/theorems/57e10639-3b53-5c74-aba6-4211deab750e
-- title:
--   Single crossing of the cutoff gain for regular noise and any prior differentiable at the critical state
-- statement:
--   Single crossing of the cutoff gain in the dissidents' regime-change game at small noise. This is the uniqueness step behind Proposition 5 and Theorem 2 of Luo, *Reputation in the Shadow of Exit*: Proposition 5, pp. 20–21, and its proof in the Appendix, pp. 35–36, where $\Phi(c,x)=U_i(c,x,x)$ is said to have a unique zero.
--
--   **Setting.** The noise density $q$ and the prior density $p$ are continuous, strictly positive, bounded and integrable, with $\int q=1$. Fix the cost $c>0$ of a failed attack and write $\theta_c=\frac1{1+c}$. For a noise level $\varsigma>0$ and a cutoff $y$, let $\Phi_\varsigma(y)$ be the interim gain from attacking at signal $y$ when all dissidents use the cutoff strategy $\mathbf 1\{x<y\}$.
--
--   **Hypotheses.**
--
--   1. Regular noise: $q$ is differentiable, and for some constant $A$,
--   $$q(w)\,(1+w^2)^2\le A,\qquad |q'(w)|\,(1+w^2)^2\le A\qquad\text{for all } w.$$
--   Normal, logistic and other exponentially decaying smooth densities qualify.
--   2. The prior $p$ is differentiable at the single point $\theta_c$, with derivative $d$.
--
--   **Statement.** There is $\varsigma_0>0$ such that for every $\varsigma\in(0,\varsigma_0)$ at which Assumption 3 holds, $\Phi_\varsigma$ crosses zero exactly once: there is $x^*$ with
--   $$\Phi_\varsigma(y)>0\ \text{ for } y<x^*,\qquad \Phi_\varsigma(y)<0\ \text{ for } y>x^*.$$
--
--   Earlier platform versions of this result required the prior to be Lipschitz with $\log p$ *strictly* differentiable at $\theta_c$, or $C^1$. Here nothing about the prior is needed beyond differentiability at the one point $\theta_c$. Assumption 3 already forces $p$ to be differentiable everywhere when $q$ is differentiable, so for such noise this single-crossing property follows from Assumption 3 alone.
--
--   **Formalization Note.** `G.gain ς c (RegimeGame.cutoff y).1 y` is $\Phi_\varsigma(y)$; the noise regularity is stated through an explicit derivative function `q'`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 5 (pp. 20-21) and Appendix proof of Proposition 5 (pp. 35-36, unique zero of Phi(c,x) = U_i(c,x,x)); used in the proof of Theorem 2 (pp. 36-37)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Proposition 5 (pp. 20-21) and its Appendix proof (pp. 35-36: "Φ(c,x) = U_i(c,x,x) ... has a unique zero"): for small noise the cutoff gain crosses zero once. Here the prior p need only be differentiable at θc = 1/(1+c), provided the noise density q and its derivative decay like |w|^(-4). -/
theorem single_crossing_smooth_noise (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt G.q (q' w) w) {A : ℝ}
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A)
    {c : ℝ} (hc : 0 < c) {d : ℝ} (hpd : HasDerivAt G.p d (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by sorry

end ReputationExit
