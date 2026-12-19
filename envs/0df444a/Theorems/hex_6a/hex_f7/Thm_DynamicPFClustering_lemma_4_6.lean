-- Prove2me | Theorems.hex_6a.hex_f7.Thm_DynamicPFClustering_lemma_4_6
-- name    : DynamicPFClustering.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:54.921497+00:00
-- url     : https://prove2.me/theorems/6af789d9-272c-5b04-83da-dc8a107614f9
-- title:
--   Lemma 4.6 — insertion-created groups are served within eight radii
-- statement:
--   Every group created in the insertion phase of a replacement round has its true enclosing center within eight group radii of the chosen closest feasible center to the inserted agent.
--
--   Differences from the source:
--   - encoding: $G_1(t)$ is the finite-set difference between the insertion-phase and pre-round group families; $M_{min}$ is the attained nearest-center choice in the problem data.
-- source:
--   arXiv:2612.10239v1, Lemma 4.6, p. 13 (PDF 13)

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

namespace DynamicPFClustering

/-- Lemma 4.6, arXiv:2612.10239v1, p. 13. -/
theorem lemma_4_6 {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    {P : Problem Agent X} {k : ℕ} (run : ReplacementExecution P k) :
    ∀ t G, G ∈ phase1Groups (run.round t) →
      dist (P.ballCenter G) (P.nearestCenter (run.round t).added) ≤ 8 * P.ballRadius G := by sorry

end DynamicPFClustering
