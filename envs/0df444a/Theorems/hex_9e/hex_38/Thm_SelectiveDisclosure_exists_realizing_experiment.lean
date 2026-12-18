-- Prove2me | Theorems.hex_9e.hex_38.Thm_SelectiveDisclosure_exists_realizing_experiment
-- name    : SelectiveDisclosure.exists_realizing_experiment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:19:01.70249+00:00
-- url     : https://prove2.me/theorems/9e38f928-1d19-5151-ac12-ebd6583fb402
-- title:
--   The commitment value at any belief is realized by an experiment
-- statement:
--   Let $E$ be an environment with finitely many states and finitely many (at least one) actions, and let $\mu\in\Delta(\Theta)$ be any belief, possibly without full support. There is an experiment $e$ (a likelihood $e(\cdot\mid\theta)\in\Delta(\mathbb N)$ for each state) whose Bayes posteriors $\mu_s$ attain the commitment value at $\mu$:
--
--   $$
--   \sum_{s\in\mathbb N}P(s)\,\bar u(\mu_s)\;=\;\operatorname{cav}\bar u(\mu),\qquad P(s)=\sum_\theta\mu(\theta)\,e(s\mid\theta).
--   $$
--
--   Optimal splits of beliefs can thus be implemented by actual experiments in the game, at every interim belief. In equilibrium constructions this lets the sender continue optimally after any history: it runs such an experiment and discloses its outcome, and receiver beliefs at fully disclosed histories are the honest posteriors.
--
--   **Formalization Note.** `cavU` and `postOf` are defined in `Definitions.Def_SelectiveDisclosure_cavU`. The experiment constructed has at most $|A|$ outcomes with positive probability.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 3 (p. 8): optimal experiments as Bayes-plausible distributions of beliefs; cf. Kamenica-Gentzkow (2011), Proposition 1

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

theorem exists_realizing_experiment {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (μ : Θ → ℝ) (hμ : μ ∈ stdSimplex ℝ Θ) :
    ∃ e : Experiment Θ,
      ∑' s, (∑ θ, μ θ * (e θ s).toReal) * E.uBar (postOf μ e s) = E.cavU μ := by sorry

end SelectiveDisclosure
