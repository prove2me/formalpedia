-- Prove2me | Theorems.hex_8f.hex_22.Thm_MindUploadOpen_AlexanderUnion_dual_collapsible
-- name    : MindUploadOpen.AlexanderUnion.dual_collapsible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:32.954935+00:00
-- url     : https://prove2.me/theorems/8f221bab-acce-5742-ba3d-5ebb8be64e97
-- title:
--   Theorem 6.3 — The dual of a convex-union realization is collapsible
-- statement:
--   If a simplicial complex K on a finite label set with n ≥ 1 is realized in some dimension as the nerve of a family of open convex sets whose union is also convex, then the Alexander dual of K collapses to the void complex.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Ground-set conventions are also explicit in Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes (PhD thesis, 2021), after Definition 1.2.6 and Section 6.5, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Theorem 6.3; also thesis Theorem 6.5.3, stated for n>=1 and Delta contained in 2^[n].

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion

theorem MindUploadOpen.AlexanderUnion.dual_collapsible
    (n : ℕ) (hn : 1 ≤ n) (K : Code n) (hK : IsSimplicial K)
    (hU : ConvexUnionRepresentable K) :
    Collapsible (alexanderDual K) := by
  sorry
