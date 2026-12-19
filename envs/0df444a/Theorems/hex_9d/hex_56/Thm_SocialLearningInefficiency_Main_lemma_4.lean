-- Prove2me | Theorems.hex_9d.hex_56.Thm_SocialLearningInefficiency_Main_lemma_4
-- name    : SocialLearningInefficiency.Main.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T18:08:49.31287+00:00
-- url     : https://prove2.me/theorems/9d56cfd8-bba8-51ad-99a4-59a63a30105d
-- title:
--   Lemma 4 — Asymptotics of action log-likelihood increments
-- statement:
--   Under the standing assumptions, the high-action update has two-sided order μ^α as μ tends
--   to zero, and the low-action update differs from log μ by a uniformly bounded constant for
--   all sufficiently small positive μ.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08812v2, Lemma 4, p. 20 (PDF p. 20)

import Definitions.hex_a4.hex_de.Def_SocialLearningInefficiency_Main_BeliefUpdates
import Definitions.hex_c8.hex_97.Def_SocialLearningInefficiency_Main_SymmetricPrivateBeliefs
import Definitions.hex_d8.hex_d1.Def_SocialLearningInefficiency_Main_TailRegular

noncomputable section

namespace SocialLearningInefficiency.Main

/-- Lemma 4, arXiv:2602.08812v2, p. 20. Both the two-sided high-action order and the
eventually uniform bounded error for the low-action update are retained. -/
theorem lemma_4 {Ω : Type*} [MeasurableSpace Ω] (m : Model Ω) (α : ℝ)
    (hcont : ContinuousPrivateCDFs m)
    (hbayes : BayesConsistentPrivateBeliefs m)
    (hsymm : SymmetricPrivateBeliefs m)
    (htail : TailRegular m α) :
    PowerTailAtZero (highUpdate m) α ∧
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ μ : ℝ, 0 < μ → μ < δ → |lowUpdate m μ - Real.log μ| ≤ C := by sorry

end SocialLearningInefficiency.Main
