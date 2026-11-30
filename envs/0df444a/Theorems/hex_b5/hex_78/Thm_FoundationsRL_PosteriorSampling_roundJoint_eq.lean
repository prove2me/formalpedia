-- Prove2me | Theorems.hex_b5.hex_78.Thm_FoundationsRL_PosteriorSampling_roundJoint_eq
-- name    : FoundationsRL.PosteriorSampling.roundJoint_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:24.496052+00:00
-- url     : https://prove2.me/theorems/b5782c65-55a5-5541-a64d-6837cb383178
-- title:
--   The joint law of a history and the next round
-- statement:
--   The joint law of $(H^{t-1},(\pi^t,r^t,\pi^\star,f^\star))$ is obtained by drawing $(M^\star,H^{t-1})$ from the joint law of the first rounds, then $\pi^t\sim p^t(\cdot\mid H^{t-1})$ and $r^t\sim M^\star(\cdot\mid\pi^t)$, and recording $\pi^\star=\pi_{M^\star}$ and $f^\star=f^{M^\star}$.
--
--   This unfolds the recursive definition of the joint law by one step and is the basic computational identity for conditioning on a history.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem roundJoint_eq {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    roundJoint μ sel π t = (jointLaw μ π t ⊗ₘ stepKernel (π.select t)).map
      (fun x => (x.1.2, (x.2.1, x.2.2, sel.toFun x.1.1, (fun a => meanReward x.1.1 a : Fin A → ℝ)))) := by sorry

end FoundationsRL.PosteriorSampling
