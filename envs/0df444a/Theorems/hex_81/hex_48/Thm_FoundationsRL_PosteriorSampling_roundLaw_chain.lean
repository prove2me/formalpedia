-- Prove2me | Theorems.hex_81.hex_48.Thm_FoundationsRL_PosteriorSampling_roundLaw_chain
-- name    : FoundationsRL.PosteriorSampling.roundLaw_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:06.103682+00:00
-- url     : https://prove2.me/theorems/814821f4-4fa0-42f5-8284-a26fead2be4f
-- title:
--   Chain rule for the posterior: conditioning on the round then on the new history
-- statement:
--   For almost every history $h$, the conditional law of $((\pi^t,r^t),(\pi^\star,f^\star))$ given $H^{t-1}=h$ is obtained by drawing $(\pi^t,r^t)$ from its conditional law and then $(\pi^\star,f^\star)$ from the posterior given the extended history $H^t=(h,\pi^t,r^t)$:
--
--   $$P_{((\pi^t,r^t),(\pi^\star,f^\star))\mid H^{t-1}=h}=P_{(\pi^t,r^t)\mid H^{t-1}=h}\otimes P_{(\pi^\star,f^\star)\mid H^t=(h,\cdot)}.$$
--
--   This is the tower property relating the posteriors of consecutive rounds, used for the entropy identity and for the symmetry step in (2.33).
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Definitions.hex_90.hex_64.Def_FoundationsRL_PosteriorSampling_posterior

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem roundLaw_chain {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      (roundLaw μ sel π t h).map (fun z => ((z.1, z.2.1), z.2.2)) =
        ((roundLaw μ sel π t h).map (fun z => (z.1, z.2.1))) ⊗ₘ
          ((posterior μ sel π (t + 1)).comap (fun y => appendRound h y)
            (measurable_appendRound.comp (measurable_const.prodMk measurable_id))) := by sorry

end FoundationsRL.PosteriorSampling
