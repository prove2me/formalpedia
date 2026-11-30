-- Prove2me | Theorems.hex_82.hex_aa.Thm_FoundationsRL_PosteriorSampling_roundLaw_reward
-- name    : FoundationsRL.PosteriorSampling.roundLaw_reward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:52.141053+00:00
-- url     : https://prove2.me/theorems/82aa7c06-caa7-49d2-9176-a8cdf7015f55
-- title:
--   Given the history, the reward has conditional mean $f^\star(\pi^t)$
-- statement:
--   Assume rewards lie in $[0,1]$ almost surely under the prior. Then for almost every history $h$:
--
--   1. under the conditional law of the round given $H^{t-1}=h$, the reward $r^t$ and all mean rewards $f^\star(a)$ lie in $[0,1]$ almost surely;
--   2. for all decisions $a,a'$,
--   $$\mathbb E_{t-1}\big[r^t\,\mathbb 1\{\pi^t=a,\pi^\star=a'\}\big]=\mathbb E_{t-1}\big[f^\star(a)\,\mathbb 1\{\pi^t=a,\pi^\star=a'\}\big].$$
--
--   The reward is drawn from $M^\star(\cdot\mid\pi^t)$, whose mean is $f^\star(\pi^t)$. This identifies the means of the conditional reward laws in (2.33) with the posterior means $\bar f^t_{\pi^\star}(\pi^t)$ and $\bar f^t(\pi^t)$.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem roundLaw_reward {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      roundLaw μ sel π t h {z | z.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a, z.2.2.2 a ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      ∀ a a' : Fin A, ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.1 ∂roundLaw μ sel π t h =
        ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.2.2 a ∂roundLaw μ sel π t h := by sorry

end FoundationsRL.PosteriorSampling
