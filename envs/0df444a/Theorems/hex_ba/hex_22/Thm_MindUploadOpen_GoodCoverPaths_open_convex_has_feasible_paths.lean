-- Prove2me | Theorems.hex_ba.hex_22.Thm_MindUploadOpen_GoodCoverPaths_open_convex_has_feasible_paths
-- name    : MindUploadOpen.GoodCoverPaths.open_convex_has_feasible_paths
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:39:09.851525+00:00
-- url     : https://prove2.me/theorems/ba22e14f-793c-5d1c-830d-459aa7c9171f
-- title:
--   Open convex neural codes have feasible paths between any two codewords
-- statement:
--   In a neural code with an open convex realization in some positive finite dimension, any two codewords can be joined by a non-repeating feasible path in the inclusion graph.
-- source:
--   Jeffs, Lienkaemper, Youngs, Order-forcing in Neural Codes, Discrete & Computational Geometry 75 (2026), 1–23; online 28 October 2025. https://link.springer.com/article/10.1007/s00454-025-00760-3 Lemma 2.6 combined with the walk-to-path observation after Definition 2.4. This milestone uses the open-convex case of the known result.

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

theorem MindUploadOpen.GoodCoverPaths.open_convex_has_feasible_paths
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (h : MindUploadOpen.ConvexCodes.OpenConvex n C)
    (a b : Finset (Fin n)) (ha : a ∈ C) (hb : b ∈ C) :
    MindUploadOpen.GoodCoverPaths.HasFeasiblePath C a b := by
  sorry
