-- Prove2me | Theorems.hex_d8.hex_14.Thm_FoundationsRL_PosteriorSampling_posterior_support
-- name    : FoundationsRL.PosteriorSampling.posterior_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:52.038598+00:00
-- url     : https://prove2.me/theorems/d814057b-4692-4177-a051-6718cba466d6
-- title:
--   The posterior of $f^\star$ is supported on $[0,1]^A$
-- statement:
--   If rewards lie in $[0,1]$ almost surely under the prior, then for almost every history $h$ the posterior of $(\pi^\star,f^\star)$ given $H^{t-1}=h$ gives full mass to mean vectors in $[0,1]^A$. In particular the posterior means $\bar f^t(a)$ and $\bar f^t_{a'}(a)$ lie in $[0,1]$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem posterior_support {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, posterior μ sel π t h {z | ∀ a, z.2 a ∈ Set.Icc (0 : ℝ) 1} = 1 := by sorry

end FoundationsRL.PosteriorSampling
