-- Prove2me | Theorems.hex_65.hex_6a.Thm_FoundationsRL_PosteriorSampling_histLaw_succ_eq
-- name    : FoundationsRL.PosteriorSampling.histLaw_succ_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:46.032052+00:00
-- url     : https://prove2.me/theorems/656a7d5c-716e-4bf8-bd4e-dee3a865ddf4
-- title:
--   The history law of the next round through the conditional round law
-- statement:
--   The law of $H^t$ is obtained by drawing $H^{t-1}$ from its law, then $(\pi^t,r^t)$ from the conditional law of the round given $H^{t-1}$, and appending:
--
--   $$P_{H^t}=\int P_{H^{t-1}}(dh)\,P_{(\pi^t,r^t)\mid H^{t-1}=h}\circ\big((\pi,r)\mapsto(h,\pi,r)\big)^{-1}.$$
--
--   It lets expectations over $H^t$ be computed as iterated expectations, the tower property used throughout the proof.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem histLaw_succ_eq {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    histLaw μ π (t + 1) = (histLaw μ π t ⊗ₘ roundLaw μ sel π t).map
      (fun x => appendRound x.1 (x.2.1, x.2.2.1)) := by sorry

end FoundationsRL.PosteriorSampling
