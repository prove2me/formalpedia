-- Prove2me | Theorems.hex_69.hex_73.Thm_MindUploadOpen_ConvexUnionGap_open_closed_equivalence
-- name    : MindUploadOpen.ConvexUnionGap.open_closed_equivalence
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:50:45.800594+00:00
-- url     : https://prove2.me/theorems/6973d572-3d5b-5f28-a380-ffc98fd65e2a
-- title:
--   Proposition 4.2 — Open and closed convex-union realization in the same dimension
-- statement:
--   For a simplicial complex K on finitely many labels and a natural number d, a d-dimensional nerve realization by open convex sets with convex union exists if and only if a d-dimensional nerve realization by closed convex sets with closed convex union exists.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; International Mathematics Research Notices 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Proposition 4.2, equivalence of (1) and (4). The polytope formulations (2) and (3) are not part of this item. The Section 2 conventions allow ghost labels and empty sets.

import Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap

theorem MindUploadOpen.ConvexUnionGap.open_closed_equivalence
    (n d : ℕ) (K : Code n) (hK : IsSimplicial K) :
    UnionRepresentable n d K ↔ ClosedUnionRepresentable n d K := by
  sorry
