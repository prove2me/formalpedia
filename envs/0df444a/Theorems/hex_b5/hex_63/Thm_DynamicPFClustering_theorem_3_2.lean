-- Prove2me | Theorems.hex_b5.hex_63.Thm_DynamicPFClustering_theorem_3_2
-- name    : DynamicPFClustering.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:24.505594+00:00
-- url     : https://prove2.me/theorems/b563330f-a436-53ea-b800-8773582d270e
-- title:
--   Theorem 3.2 — linear incremental PF lower bound for LSC and non-truncated GCCC
-- statement:
--   For either LSC or non-truncated GCCC and every $k\ge8$, there is an incremental real-line instance, insertion sequence, and allowed tie-breaking execution that starts PF and later violates $\lfloor k/4\rfloor$-PF.
--
--   Differences from the source:
--   - reading: the rule responds exactly to insertions that create a new blocking coalition (one of at least $\lceil|N|/k\rceil$ agents containing the new agent that strictly prefers a feasible center to all current centers), by adding such a center and removing one of the $k+1$; insertions creating none leave the centers unchanged.
--   - reading: the printed $\Omega(k)$ is made explicit using its proof: for every $k\ge8$ the approximation factor exceeds $\lfloor k/4\rfloor$.
--   - encoding: the existential tie-breaking rule is represented by one nondeterministic algorithm execution of the fixed insertion sequence.
-- source:
--   arXiv:2612.10239v1, Theorem 3.2, p. 7 and proof, pp. 29-30 (PDF 7, 29-30)

import Definitions.hex_5c.hex_53.Def_DynamicPFClustering_Negative

set_option autoImplicit false

open Classical

noncomputable section

namespace DynamicPFClustering

/-- Theorem 3.2, arXiv:2612.10239v1, p. 7 and Appendix A, pp. 29--30.  The proof's
`Ω(k)` is made explicit: for every `k ≥ 8`, a tie-breaking execution violates
`floor(k/4)`-PF. -/
theorem theorem_3_2 (rule : NaturalRule)
    (hrule : rule = .lsc ∨ rule = .gcccNontruncated) (k : ℕ) (hk : 8 ≤ k) :
    ∃ (P : Problem ℕ ℝ) (moves : ℕ → NaturalMove ℕ ℝ)
      (N : ℕ → Population ℕ) (C : ℕ → CenterSet ℝ),
      IsNaturalInsertionRun P rule k moves N C ∧
      P.SatisfiesPF (N 0) (C 0) 1 1 (Problem.proportionalThreshold (N 0) k) ∧
      ∃ t, ¬ P.SatisfiesPF (N t) (C t) 1 (↑(k / 4) : ℝ)
        (Problem.proportionalThreshold (N t) k) := by sorry

end DynamicPFClustering
