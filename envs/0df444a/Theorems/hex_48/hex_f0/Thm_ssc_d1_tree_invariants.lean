-- Prove2me | Theorems.hex_48.hex_f0.Thm_ssc_d1_tree_invariants
-- name    : ssc_d1_tree_invariants
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:08.377253+00:00
-- url     : https://prove2.me/theorems/48f03153-3aa2-512c-ae30-b33ee7558962
-- title:
--   Every reachable internal network remains valid, sparse and polynomial in vertex count
-- statement:
--   Induction along the scheduled recursion preserves the degree limit, the original edge budget times eight to the depth, and positive precision. The number of vertices grows by at most three times the root edge budget per level.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, the induced recursion tree. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_38.hex_bb.Def_SscTreeCalls

theorem ssc_d1_tree_invariants (C b : ℕ) (I : Ssc.D1.Input) (admiss : Ssc.D1.Admissible C b I) (entry : Ssc.D1.Entry I)
    {f : Polynomial ℤ} (mon : f.Monic) (degree : 0<f.natDegree) {d p : ℕ} {G : Ssc.D1.PortNetwork (Ssc.D1.integralTower f I.ell)}
    (call : Ssc.D1.TreeCall mon I entry d G p) :
    G.Valid (Ssc.D1.degreeLimit I.s) ∧ G.edges*8^d≤C*I.s ∧ 0<p ∧
      G.left+G.right≤I.left+I.right+3*(C*I.s)*d := by sorry
