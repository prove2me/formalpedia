-- Prove2me | Theorems.hex_89.hex_6e.Thm_MindUpload_DuplicateAudit_exactDeduplicatedFavorableCount
-- name    : MindUpload.DuplicateAudit.exactDeduplicatedFavorableCount
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T02:30:39.765427+00:00
-- url     : https://prove2.me/theorems/896e0d73-66e1-57af-bdb6-e4ac507b62e0
-- title:
--   Exact favorable-study counts after unlinked repeated mentions are deduplicated
-- statement:
--   A research review extraction retains $P$ favorable mentions and $N$ nonfavorable mentions but loses the mapping from mentions to studies. An independent index gives exactly $U$ distinct studies represented. Each study appears between one and $R$ times, where $R\ge1$ is known, and every mention of that study has the same binary classification. Counts are nonnegative integers; favorable is a label in this synthetic audit, not an effect-size estimate.
--
--   For a proposed number $K$ of distinct favorable studies, prove that the reports admit that completion exactly when
--   $$
--   0\le K\le U,\qquad K\le P\le RK,\qquad U-K\le N\le R(U-K).
--   $$
--   Equivalently, possible $K$ are exactly the integers from $\max(\lceil P/R\rceil,U-N)$ to $\min(P,U-\lceil N/R\rceil)$, calculated as signed integers. An empty interval means the summaries are incompatible. The formal statement uses lists of mention multiplicities and avoids division. This only tests numerical consistency; it does not resolve citation identities, validate study classifications, or cover studies with inconsistent mention labels.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace MindUpload.DuplicateAudit

theorem exactDeduplicatedFavorableCount
    (U P N R K : ℕ) (hR : 1 ≤ R) :
    (∃ pos neg : List ℕ, pos.length = K ∧ pos.length + neg.length = U ∧
      pos.sum = P ∧ neg.sum = N ∧
      (∀ m ∈ pos, 1 ≤ m ∧ m ≤ R) ∧
      (∀ m ∈ neg, 1 ≤ m ∧ m ≤ R)) ↔
    K ≤ U ∧ K ≤ P ∧ U-K ≤ N ∧ P ≤ K*R ∧ N ≤ (U-K)*R := by sorry

end MindUpload.DuplicateAudit
