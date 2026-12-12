-- Prove2me | Theorems.hex_bc.hex_1d.Thm_MindUploadOpen_GoodCoverPaths_good_cover_feasible_paths_question
-- name    : MindUploadOpen.GoodCoverPaths.good_cover_feasible_paths_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:39:18.02017+00:00
-- url     : https://prove2.me/theorems/bc1dc548-f0e4-5da0-9c28-cd3f8f0a1816
-- title:
--   Can every pair of codewords in a good-cover neural code be joined by a feasible path?
-- statement:
--   Prove or disprove the proposition that, for any finite neural code realized by a good cover that is all open or all closed, a non-repeating feasible path exists between any two codewords.
-- source:
--   Jeffs, Lienkaemper, Youngs, Order-forcing in Neural Codes, Discrete & Computational Geometry 75 (2026), 1–23; online 28 October 2025. https://link.springer.com/article/10.1007/s00454-025-00760-3 Section 5, Question 2. The positive proposition is the prove-or-disprove target; the authors ask a question rather than explicitly assert an affirmative conjecture. Confirmed open in the published text; no later resolution found in related searches on 3 December 2026.

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

theorem MindUploadOpen.GoodCoverPaths.good_cover_feasible_paths_question
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.GoodCoverPaths.GoodCover n C)
    (a b : Finset (Fin n)) (ha : a ∈ C) (hb : b ∈ C) :
    MindUploadOpen.GoodCoverPaths.HasFeasiblePath C a b := by
  sorry
