-- Prove2me | Theorems.hex_9c.hex_1e.Thm_FoundationsRL_PosteriorSampling_select_eq_optPosterior
-- name    : FoundationsRL.PosteriorSampling.select_eq_optPosterior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:31.638208+00:00
-- url     : https://prove2.me/theorems/9c1e65af-c028-575c-b968-a2ab2aeb8a2b
-- title:
--   Posterior sampling plays the posterior of $\pi^\star$
-- statement:
--   If $\pi$ is the posterior sampling algorithm, then for every round $t<T$ and almost every history $h$, the decision distribution equals the posterior of the optimal decision:
--
--   $$p^t(\cdot\mid h)=P_{\pi^\star\mid H^{t-1}=h}.$$
--
--   The definition of posterior sampling is stated on joint laws; this identifies it with the posterior built from the regular conditional distribution of $(\pi^\star,f^\star)$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_86.hex_88.Def_FoundationsRL_PosteriorSampling_IsPosteriorSampling
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem select_eq_optPosterior {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) (t : ℕ) (ht : t < T) :
    ∀ᵐ h ∂histLaw μ π t, π.select t h = optPosterior μ sel π t h := by sorry

end FoundationsRL.PosteriorSampling
