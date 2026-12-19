-- Prove2me | Theorems.hex_98.hex_e9.Thm_ReputationExit_assumption_3_chirp_noise
-- name    : ReputationExit.assumption_3_chirp_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:11:37.838009+00:00
-- url     : https://prove2.me/theorems/98e9fdc9-514d-5dd8-a53f-d8b4642b68f9
-- title:
--   Assumption 3 for chirp-modulated hyperbolic secant noise
-- statement:
--   An explicit noise density for which Assumption 3 of Luo, *Reputation in the Shadow of Exit* (p. 20) holds, but which is far from log-concave.
--
--   **Noise.** For $0\le a\le\frac12$ and $K\in\mathbb R$, define the **chirp noise**
--   $$q(e)=\frac{1}{Z}\,\operatorname{sech}(e)\,\big(1+a\sin(K\cosh e)\big),\qquad Z=\int_{\mathbb R}\operatorname{sech}(e)\,\big(1+a\sin(K\cosh e)\big)\,de.$$
--   It is a symmetric, smooth probability density. Its local oscillation frequency $K\sinh e$ grows like $e^{|e|}$, while its envelope decays like $e^{-|e|}$. Consequently $q'$ is bounded but does **not** decay, the likelihood ratio is not monotone, and $q$ is not log-concave when $aK\ne0$.
--
--   **Prior.** Let $p$ be a positive, bounded, differentiable probability density, symmetric about $\mu\in(0,1)$, with
--   $$|p'(t)|\le\big(S+g(t)\big)\,p(t)\qquad\text{for all }t,$$
--   where $S\ge0$ and $g\ge0$ is integrable with $\int g\le G_0$.
--
--   **Statement.** If the noise level $\varsigma>0$ satisfies
--   $$S\varsigma\le\frac{(1-a)^2}{64(1+a)^2}\qquad\text{and}\qquad G_0\le\frac{(1-a)^4}{768(1+a)^4},$$
--   then the regime game with prior $p$ and noise $q$ satisfies Assumption 3 at $\varsigma$.
--
--   Footnote 21 of the paper remarks that Assumption 3 is satisfied in all global-games settings studied in the literature. The chirp noise shows that it is also satisfied far outside that class. This matters for the role of the noise distribution in Theorem 2: Assumption 3 alone does not force the regularity, such as decay of $q'$, that the single-crossing arguments behind Theorem 2 use.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3 and footnote 21, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20 (and footnote 21): Assumption 3 holds for a non-log-concave "chirp" noise density, the hyperbolic secant modulated by 1 + a sin(K cosh e), whenever the prior is regular at the scale ς. -/
theorem assumption_3_chirp_noise (a K : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ) (p p' g : ℝ → ℝ) (S G0 ς : ℝ)
    (hς : 0 < ς) (hpd : ∀ t, HasDerivAt p (p' t) t) (hpos : ∀ t, 0 < p t)
    (hbdd : BddAbove (Set.range p)) (hpi : Integrable p) (hp1 : ∫ t, p t = 1)
    (hsym : ∀ x, p (mu + x) = p (mu - x)) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1)
    (hg : ∀ t, 0 ≤ g t) (hgi : Integrable g) (hG : ∫ t, g t ≤ G0)
    (hb : ∀ t, |p' t| ≤ (S + g t) * p t) (hS : 0 ≤ S)
    (hSς : S * ς ≤ (1 - a) ^ 2 / (64 * (1 + a) ^ 2))
    (hG0 : G0 ≤ (1 - a) ^ 4 / (768 * (1 + a) ^ 4)) :
    let Z : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * Real.sin (K * Real.cosh e))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * Real.sin (K * Real.cosh e)) / Z
    (⟨cmax, hcmax, kappa, mu, p, q⟩ : RegimeGame).Assumption3 ς := by sorry

end ReputationExit
