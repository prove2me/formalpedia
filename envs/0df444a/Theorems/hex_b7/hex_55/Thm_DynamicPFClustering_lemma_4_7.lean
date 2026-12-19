-- Prove2me | Theorems.hex_b7.hex_55.Thm_DynamicPFClustering_lemma_4_7
-- name    : DynamicPFClustering.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:56.221507+00:00
-- url     : https://prove2.me/theorems/b755c4ce-f8db-5f2f-97ae-7e6c66d85888
-- title:
--   Lemma 4.7 — deletion-created groups are served within seven radii
-- statement:
--   Every group created in the deletion phase of a replacement round has its true enclosing center within seven group radii of the chosen closest feasible center to the deleted agent.
--
--   Differences from the source:
--   - encoding: $\mathcal G_2(t)$ is the post-round family minus the insertion-phase groups with the deleted agent removed, i.e. exactly the groups returned by QualifiedGroupCapture in Phase 2 (a surviving group that loses $i_d$ is not a created group); $M_{min}$ is explicit attained data.
-- source:
--   arXiv:2612.10239v1, Lemma 4.7, p. 14 (PDF 14)

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 4.7, arXiv:2612.10239v1, p. 14. -/
theorem lemma_4_7 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {k : ℕ} (run : ReplacementExecution P k) :
    ∀ t G, G ∈ phase2Groups (run.round t) →
      dist (P.ballCenter G) (P.nearestCenter (run.round t).deleted) ≤ 7 * P.ballRadius G := by sorry

end DynamicPFClustering
