-- Prove2me | Theorems.hex_98.hex_91.Thm_SocialLearningInefficiency_Main_corollary_1
-- name    : SocialLearningInefficiency.Main.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:50:25.504862+00:00
-- url     : https://prove2.me/theorems/98913cfa-aa25-51f5-8cb2-cf2889199c2c
-- title:
--   Corollary 1 — Disclosure without transfers is inefficient
-- statement:
--   Under the standing assumptions and α≥1, every Bayes-plausible information-disclosure policy
--   with identically zero transfers yields infinite expected total mistakes.
--
--   Differences from the source:
--   - encoding: The source uses times t≥1 and the phrase inefficient learning. → Lean uses n≥0 for source time n+1 and expands inefficiency as failure of finiteness of the ℝ≥0∞ sum of uniform-prior mistake probabilities; reason: this is exactly the paper's definition of inefficient learning under a shifted time index.
-- source:
--   arXiv:2602.08812v2, Corollary 1, p. 11 (PDF p. 11)

import Definitions.hex_80.hex_56.Def_SocialLearningInefficiency_Main_EfficientLearning
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Corollary 1, arXiv:2602.08812v2, p. 11. -/
theorem corollary_1 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) (halpha : 1 ≤ α) :
    ∀ (p : DisclosurePolicy m) (τ : TransferScheme), NoTransfers τ →
      ∀ r : Process m p τ, ¬ EfficientLearning r := by sorry

end SocialLearningInefficiency.Main
