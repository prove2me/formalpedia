-- Prove2me | Theorems.hex_d7.hex_9e.Thm_MindUploadOpen_AlexanderUnion_dual_representability_question
-- name    : MindUploadOpen.AlexanderUnion.dual_representability_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:41.9837+00:00
-- url     : https://prove2.me/theorems/d79ef3f3-8b44-5181-9f9a-6de07647d5c9
-- title:
--   Is convex union representability preserved under Alexander duality?
-- statement:
--   The affirmative proposition of the question whether, when a simplicial complex K on a finite label set with n ≥ 1 is realized in some finite dimension as the nerve of a family of open convex sets whose union is also convex, the Alexander dual of K also admits such a convex union realization in some finite dimension. The dimensions of the original and the dual need not be the same.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Ground-set conventions are also explicit in Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes (PhD thesis, 2021), after Definition 1.2.6 and Section 6.5, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 10.3, positive formulation of an open question; also thesis Question 7.4.3. Use n>=1 as in Section 6. No same-dimension claim, and no claim that the authors conjecture the affirmative answer.

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion

theorem MindUploadOpen.AlexanderUnion.dual_representability_question
    (n : ℕ) (hn : 1 ≤ n) (K : Code n) (hK : IsSimplicial K)
    (hU : ConvexUnionRepresentable K) :
    ConvexUnionRepresentable (alexanderDual K) := by
  sorry
