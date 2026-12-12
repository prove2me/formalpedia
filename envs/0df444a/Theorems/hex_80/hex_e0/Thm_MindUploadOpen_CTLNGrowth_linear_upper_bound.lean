-- Prove2me | Theorems.hex_80.hex_e0.Thm_MindUploadOpen_CTLNGrowth_linear_upper_bound
-- name    : MindUploadOpen.CTLNGrowth.linear_upper_bound
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:44:45.290123+00:00
-- url     : https://prove2.me/theorems/80e0a52c-4c95-503e-981f-fb8a7c6f93e5
-- title:
--   Known upper bound — the admissible inhibition ratio for a non-clique is at most the circuit size
-- statement:
--   For every n≥3, every element q of the threshold-defining set (1 or the inhibition ratio of an eligible non-clique circuit) is at most n−2, and its real supremum q*(n) is also at most n−2. The bound on the set itself is stated explicitly, avoiding vacuous truth from the default real supremum of an unbounded set.
-- source:
--   Weida Liu, Unbounded Parameter Thresholds for Non-Clique Stable Fixed Points in Combinatorial Threshold-Linear Networks, arXiv:2612.00072v1 (30 Nov 2026), Sections 1-2 and Section 5 Discussion and Open Questions. https://arxiv.org/html/2612.00072v1 Section 1, consequence of Geneson's linear sufficient bound. Restrict n≥3; the empty-family convention is 1.

import Definitions.hex_cc.hex_be.Def_MOP_CTLNGrowth

namespace MindUploadOpen.CTLNGrowth
theorem linear_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    (∀ q : ℝ, q = 1 ∨ Witness n q → q ≤ (n : ℝ) - 2) ∧
      threshold n ≤ (n : ℝ) - 2 := by sorry
end MindUploadOpen.CTLNGrowth
