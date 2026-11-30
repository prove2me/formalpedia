-- Prove2me | Theorems.hex_64.hex_d1.Thm_FoundationsRL_PosteriorSampling_rewardInfoGain_eq_posteriorInfoGain
-- name    : FoundationsRL.PosteriorSampling.rewardInfoGain_eq_posteriorInfoGain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:11.943027+00:00
-- url     : https://prove2.me/theorems/64d148b7-2f38-410e-a234-f17e4ce5aab4
-- title:
--   Symmetry step of (2.33): reward information equals information about $\pi^\star$
-- statement:
--   For every policy, round and almost every history,
--
--   $$\mathbb E_{t-1}\big[D_{\mathsf{KL}}(P_{r^t\mid\pi^\star,\pi^t,H^{t-1}}\,\|\,P_{r^t\mid\pi^t,H^{t-1}})\big]=\mathbb E_{t-1}\big[D_{\mathsf{KL}}(P_{\pi^\star\mid H^t}\,\|\,P_{\pi^\star\mid H^{t-1}})\big].$$
--
--   This is the equality in (2.33): it applies the symmetry $\mathbb E_X[D_{\mathsf{KL}}(P_{Y\mid X}\|P_Y)]=\mathbb E_Y[D_{\mathsf{KL}}(P_{X\mid Y}\|P_X)]$ to $X=\pi^\star$, $Y=r^t$ given $\pi^t$ and the history, using that $\pi^t$ is independent of $\pi^\star$ given the history.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §2.6, pp. 35–36 (proof of Proposition 6)

import Mathlib
import Definitions.hex_67.hex_a5.Def_FoundationsRL_PosteriorSampling_infoGain

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory
open scoped ENNReal

namespace FoundationsRL.PosteriorSampling

theorem rewardInfoGain_eq_posteriorInfoGain {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, rewardInfoGain μ sel π t h = posteriorInfoGain μ sel π t h := by sorry

end FoundationsRL.PosteriorSampling
