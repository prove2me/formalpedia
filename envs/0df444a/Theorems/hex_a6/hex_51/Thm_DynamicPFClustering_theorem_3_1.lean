-- Prove2me | Theorems.hex_a6.hex_51.Thm_DynamicPFClustering_theorem_3_1
-- name    : DynamicPFClustering.theorem_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:25.924603+00:00
-- url     : https://prove2.me/theorems/a651b7b5-6f99-5deb-8cbf-b15ba22d558f
-- title:
--   Theorem 3.1 — no finite replacement PF approximation for LSC or GCCC
-- statement:
--   For each of LSC, truncated GCCC, and non-truncated GCCC, there is a replacement instance and adaptive adversary with at least one valid execution such that every execution allowed by arbitrary tie-breaking eventually violates $\alpha$-PF for every finite $\alpha\ge1$.
--
--   Differences from the source:
--   - reading: the rule responds exactly to arrivals that create a new blocking coalition (one of at least $\lceil|N|/k\rceil$ agents containing the new agent that strictly prefers a feasible center to all current centers), by adding such a center and removing one of the $k+1$; the adversary's move names the added center.
--   - encoding: the two far-apart lines of Appendix A are embedded as two horizontal regions of $\mathbb R^2$, and the adversary is a function of the center history; quantifying over all resulting executions expresses “irrespective of tie breaking.”
-- source:
--   arXiv:2612.10239v1, Theorem 3.1, p. 7 and proof, pp. 28-29 (PDF 7, 28-29)

import Definitions.hex_5c.hex_53.Def_DynamicPFClustering_Negative

set_option autoImplicit false

open Classical

noncomputable section

namespace DynamicPFClustering

/-- Theorem 3.1, arXiv:2612.10239v1, p. 7 and Appendix A, pp. 28--29.
The adaptive adversary is fixed before quantifying over executions, so the conclusion covers every
tie-breaking behavior of each rule. -/
theorem theorem_3_1 (rule : NaturalRule) :
    ∃ (P : Problem ℕ (ℝ × ℝ))
      (A : ReplacementAdversary ℕ (ℝ × ℝ))
      (N0 : Population ℕ) (C0 : CenterSet (ℝ × ℝ)),
      (∃ (N : ℕ → Population ℕ) (C : ℕ → CenterSet (ℝ × ℝ)),
        N 0 = N0 ∧ C 0 = C0 ∧ IsNaturalReplacementRun P rule 4 A N C) ∧
      ∀ (N : ℕ → Population ℕ) (C : ℕ → CenterSet (ℝ × ℝ)),
        N 0 = N0 → C 0 = C0 → IsNaturalReplacementRun P rule 4 A N C →
        ∀ alpha : ℝ, 1 ≤ alpha → ∃ t,
          ¬ P.SatisfiesPF (N t) (C t) 1 alpha (Problem.proportionalThreshold (N t) 4) := by sorry

end DynamicPFClustering
