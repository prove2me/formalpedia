-- Prove2me | Theorems.hex_b2.hex_13.Thm_DynamicPFClustering_lemma_5_4
-- name    : DynamicPFClustering.lemma_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:41.888299+00:00
-- url     : https://prove2.me/theorems/b213cb17-6dea-581d-b9f3-55ddf31f2a7f
-- title:
--   Lemma 5.4 — every non-reset maintained group has its true center selected
-- statement:
--   At every round, every currently maintained group outside the outstanding reset collection has its true enclosing center in the selected center set.
--
--   Differences from the source:
--   - encoding: $\mathcal G(t)\setminus\mathcal G_{reset}$ is the Finset difference in the post-round state; the reset collection shrinks exactly in Phase 2 of Algorithm 7.
-- source:
--   arXiv:2612.10239v1, Lemma 5.4, p. 21 (PDF 21)

import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 5.4, arXiv:2612.10239v1, p. 21. -/
theorem lemma_5_4 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {mode : DynamicMode} {k : ℕ} (run : DynamicExecution P mode k) :
    ∀ t G, G ∈ (run.round t).after.groups \ (run.round t).after.resetGroups →
      P.ballCenter G ∈ (run.round t).after.centers := by sorry

end DynamicPFClustering
