-- Prove2me | Theorems.hex_9d.hex_d8.Thm_MindUploadOpen_IteratedSubdivision_finite_iteration_question
-- name    : MindUploadOpen.IteratedSubdivision.finite_iteration_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:07:34.781919+00:00
-- url     : https://prove2.me/theorems/9dd8a415-a964-5a20-ab2a-d19d2f4bacca
-- title:
--   Does every collapsible complex become convex-union representable after finitely many barycentric subdivisions?
-- statement:
--   The proposition is that for every finite collapsible simplicial complex, some finite number of barycentric subdivisions can be realized as the nerve of a family of open convex sets with convex union in some finite-dimensional real space.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . The paragraph immediately after Question 10.5 explicitly proposes iterated barycentric subdivision. This formalizes the existence of a finite successful iteration count for each collapsible complex, allowing count zero; it asserts neither a common count nor persistence at all larger counts. A negative answer concerns this prescribed subdivision method and does not settle the broader arbitrary-subdivision question. The affirmative branch is not attributed as an established positive conjecture. See also Jeffs PhD thesis (2021), Question 7.4.8 and Remark 7.4.9, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf .

import Definitions.hex_9d.hex_66.Def_MOP_IteratedSubdivision

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion MindUploadOpen.IteratedSubdivision

theorem MindUploadOpen.IteratedSubdivision.finite_iteration_question
    (n : ℕ) (K : Code n) (hK : IsSimplicial K) (hcollapse : Collapsible K) :
    ∃ r : ℕ, ConvexUnionRepresentable (iterateSubdivision r ⟨n, K⟩).2 := by
  sorry
