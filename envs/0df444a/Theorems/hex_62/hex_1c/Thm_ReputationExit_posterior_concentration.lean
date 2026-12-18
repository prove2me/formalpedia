-- Prove2me | Theorems.hex_62.hex_1c.Thm_ReputationExit_posterior_concentration
-- name    : ReputationExit.posterior_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:15:05.226645+00:00
-- url     : https://prove2.me/theorems/621caf49-f4cd-5805-92e1-4fdbe0cf831c
-- title:
--   Vanishing noise: the posterior $F_\theta(\cdot\mid x)$ concentrates at the signal $x$
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ of the strength $\theta$ and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density. A dissident observes $x=\theta+\varsigma\varepsilon$. Her posterior CDF of the strength is
--
--   $$
--   F^\varsigma_\theta(t\mid x)=\frac{\int_{-\infty}^t p(\theta)\,q\!\left(\frac{x-\theta}{\varsigma}\right)d\theta}{\int_{\mathbb R} p(\theta)\,q\!\left(\frac{x-\theta}{\varsigma}\right)d\theta}.
--   $$
--
--   Then the posterior concentrates on the signal as the noise vanishes: for every signal $x$ and every $t$,
--
--   $$
--   \lim_{\varsigma\downarrow0}F^\varsigma_\theta(t\mid x)=\begin{cases}1,& x<t,\\[2pt] 0,& x>t.\end{cases}
--   $$
--
--   This formalizes the step "people become extremely sure about the state" in the proof of Theorem 2 (p. 36 of the source). Combined with the monotonicity of $F_\theta(t\mid\cdot)$ in the signal (Assumption 3(2)), it yields for small noise the dominance regions in the signal space that start the iterated-dominance argument for Proposition 5, uniformly over costs $c$ in a bounded range.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, p. 36 ("people become extremely sure about the state" as ς → 0)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem posterior_concentration (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) (x t : ℝ) :
    (x < t → Tendsto (fun ς => G.condCdfTheta ς x t) (𝓝[>] 0) (𝓝 1)) ∧
    (t < x → Tendsto (fun ς => G.condCdfTheta ς x t) (𝓝[>] 0) (𝓝 0)) := by sorry
