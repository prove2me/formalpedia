-- Prove2me | Theorems.hex_79.hex_77.Thm_ReputationExit_assumption_3_comparable_noise
-- name    : ReputationExit.assumption_3_comparable_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:20:49.150651+00:00
-- url     : https://prove2.me/theorems/7977084e-08e1-52dc-b490-c9baf820f6ec
-- title:
--   Assumption 3 for noise comparable to $e^{-|e|}$ (no log-concavity)
-- statement:
--   A sufficient condition for **Assumption 3** of Luo, *Reputation in the Shadow of Exit* (p. 20) that does **not** require a log-concave noise density.
--
--   **Noise.** Let $q$ be a symmetric probability density on $\mathbb R$ that is continuously differentiable with bounded derivative, $|q'|\le Q'$. Suppose there are constants $0<c_1\le c_2$ such that
--   $$c_1e^{-|e|}\le q(e)\le c_2e^{-|e|}\qquad\text{for all }e\in\mathbb R,$$
--   and write $\rho=c_2/c_1$. Between these two envelopes $q$ may oscillate arbitrarily, so the likelihood ratio need not be monotone.
--
--   **Prior.** Let $p$ be a positive, bounded, differentiable probability density, symmetric about $\mu\in(0,1)$. Suppose its derivative obeys
--   $$|p'(t)|\le \big(S+g(t)\big)\,p(t)\qquad\text{for all }t,$$
--   where $S\ge0$ is a constant and $g\ge0$ is integrable with $\int g\le G_0$. Thus the log-derivative of $p$ is a bounded part $S$ plus a part $g$ of small total mass; $G_0$ bounds the total variation of the "wiggly" part of $\log p$.
--
--   **Statement.** Let $\varsigma>0$ be a noise level with
--   $$S\varsigma\le\frac{1}{16\rho}\qquad\text{and}\qquad G_0\le\frac{1}{48\rho^2}.$$
--   Then the regime game with prior $p$ and noise $q$ satisfies Assumption 3 at $\varsigma$. In particular, the first-order beliefs $F_\theta(\theta\mid x)$ and the second-order beliefs $F_x(x'\mid x)$ are both non-increasing in the signal $x$.
--
--   For log-concave noise, monotonicity of beliefs is the classical consequence of the monotone likelihood ratio property. This result shows that Assumption 3 also holds for noise densities that are far from log-concave, provided the prior is regular at the scale $\varsigma$. Such densities are the natural test cases for the role of Assumption 3 in Theorem 2.
--
--   **Formalization Note.** The constants $16$ and $48$ are not optimized.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3, p. 20 (sufficient condition for non-log-concave noise)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20: a sufficient condition without log-concavity. The noise density is C¹ with bounded derivative and squeezed between multiples of e^{-|e|}; the prior has log-derivative bounded by S + g with g integrable and small; then Assumption 3 holds at every noise level ς with S ς ≤ c₁/(16 c₂). -/
theorem assumption_3_comparable_noise (q q' : ℝ → ℝ) (Q' c1 c2 : ℝ) (hqd : ∀ e, HasDerivAt q (q' e) e)
    (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q') (hc1 : 0 < c1)
    (hlo : ∀ e, c1 * Real.exp (-|e|) ≤ q e) (hhi : ∀ e, q e ≤ c2 * Real.exp (-|e|))
    (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ 1 / (16 * (c2 / c1))) (hG0 : G0 ≤ 1 / (48 * (c2 / c1) ^ 2)) :
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
