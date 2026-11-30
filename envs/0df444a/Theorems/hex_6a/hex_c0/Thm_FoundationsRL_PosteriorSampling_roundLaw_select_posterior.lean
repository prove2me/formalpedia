-- Prove2me | Theorems.hex_6a.hex_c0.Thm_FoundationsRL_PosteriorSampling_roundLaw_select_posterior
-- name    : FoundationsRL.PosteriorSampling.roundLaw_select_posterior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:41.537945+00:00
-- url     : https://prove2.me/theorems/6ac044be-d91f-44ad-a73e-f874eda2f79c
-- title:
--   Given the history, the decision is independent of $(\pi^\star,f^\star)$
-- statement:
--   For almost every history $h$, the conditional law of $(\pi^t,(\pi^\star,f^\star))$ given $H^{t-1}=h$ is the product of the decision distribution $p^t(\cdot\mid h)$ and the posterior of $(\pi^\star,f^\star)$:
--
--   $$P_{(\pi^t,\pi^\star,f^\star)\mid H^{t-1}=h}=p^t(\cdot\mid h)\otimes P_{(\pi^\star,f^\star)\mid H^{t-1}=h}.$$
--
--   The learner's decision is drawn from the history only, so it is conditionally independent of the model given the history (Foster & Rakhlin, p. 31). This is used in the proof of the per-round regret identity and of (2.33).
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem roundLaw_select_posterior {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      (roundLaw μ sel π t h).map (fun z => (z.1, z.2.2)) = (π.select t h).prod (posterior μ sel π t h) := by sorry

end FoundationsRL.PosteriorSampling
