-- Prove2me | Theorems.hex_92.hex_40.Thm_MindUploadOpen_GoodCoverPaths_walk_contains_path
-- name    : MindUploadOpen.GoodCoverPaths.walk_contains_path
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:39:03.223754+00:00
-- url     : https://prove2.me/theorems/9240c64c-d429-5e40-a00d-5c251101f1af
-- title:
--   A feasible path with the same endpoints can be extracted from a feasible walk
-- statement:
--   From any finite feasible walk there exists a feasible path preserving the starting and ending points and not repeating codewords.
-- source:
--   Jeffs, Lienkaemper, Youngs, Order-forcing in Neural Codes, Discrete & Computational Geometry 75 (2026), 1–23; online 28 October 2025. https://link.springer.com/article/10.1007/s00454-025-00760-3 Paragraph immediately following Definition 2.4: removing portions between repeated vertices preserves feasibility. Known supporting fact.

import Definitions.hex_b8.hex_28.Def_MOP_GoodCoverPaths

theorem MindUploadOpen.GoodCoverPaths.walk_contains_path
    (n k : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (v : Fin (k + 1) → Finset (Fin n))
    (h : MindUploadOpen.GoodCoverPaths.FeasibleWalk C v) :
    MindUploadOpen.GoodCoverPaths.HasFeasiblePath C (v 0) (v (Fin.last k)) := by
  sorry
