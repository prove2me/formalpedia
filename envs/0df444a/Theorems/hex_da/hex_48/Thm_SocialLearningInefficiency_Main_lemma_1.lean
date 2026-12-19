-- Prove2me | Theorems.hex_da.hex_48.Thm_SocialLearningInefficiency_Main_lemma_1
-- name    : SocialLearningInefficiency.Main.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:48:36.401392+00:00
-- url     : https://prove2.me/theorems/da487ce9-54cc-58ff-9015-10ab7724e67a
-- title:
--   Lemma 1 — Uniform bound on private-signal improvement
-- statement:
--   Under the standing binary social-learning assumptions, there is ε>0 depending only on the
--   private-belief environment such that, for every disclosure policy, transfer scheme, induced
--   process, and time, the informed agent's mistake probability is at least ε times the mistake
--   probability before observing the private signal.
--
--   Differences from the source:
--   - encoding: Source time is t=1,2,... and probabilities are written under the uniform prior. → Lean time n starts at 0 for source time n+1 and writes the uniform-prior probability as the average of the two state laws; reason: this is an index and probability-space encoding with the same infinite sequence and probabilities.
-- source:
--   arXiv:2602.08812v2, Lemma 1, p. 14 (PDF p. 14)

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

open scoped ENNReal

namespace SocialLearningInefficiency.Main

/-- Lemma 1, arXiv:2602.08812v2, p. 14. The positive comparison constant depends only on
the fixed private-belief environment, and is uniform over disclosure, transfers, and time. -/
theorem lemma_1 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (p : DisclosurePolicy m) (τ : TransferScheme) (r : Process m p τ) (n : ℕ),
        ENNReal.ofReal ε * preSignalMistakeProbability m p τ n ≤ mistakeProbability r n := by sorry

end SocialLearningInefficiency.Main
