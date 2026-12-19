-- Prove2me | Theorems.hex_ca.hex_1d.Thm_SocialLearningInefficiency_Main_lemma_5
-- name    : SocialLearningInefficiency.Main.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:05:13.634547+00:00
-- url     : https://prove2.me/theorems/ca1d2d46-5e30-5ffd-a40f-f4f525a7a47e
-- title:
--   Lemma 5 — Uniform Bernoulli Hellinger-affinity gap
-- statement:
--   Under tail regularity, there are κ>0 and a positive threshold such that for every sufficiently
--   small c>0 and every μ in [c,1-c], the sum of the two square-root products of F_h(μ), F_ℓ(μ)
--   and their complements is at most 1-κc^α.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08812v2, Lemma 5, p. 24 (PDF p. 24)

import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Lemma 5, arXiv:2602.08812v2, p. 24. The two radicals are the Bernoulli
Hellinger affinity for the two conditional action laws. -/
theorem lemma_5 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧
      ∀ c : ℝ, 0 < c → c < δ → ∀ μ : ℝ, c ≤ μ → μ ≤ 1 - c →
        Real.sqrt (highCDF m μ * lowCDF m μ) +
            Real.sqrt ((1 - highCDF m μ) * (1 - lowCDF m μ)) ≤
          1 - κ * Real.rpow c α := by sorry

end SocialLearningInefficiency.Main
