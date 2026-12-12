-- Prove2me | Theorems.hex_9e.hex_92.Thm_MindUploadOpen_CanonicalDegree_fixed_degree_recognition_question
-- name    : MindUploadOpen.CanonicalDegree.fixed_degree_recognition_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:17:40.290579+00:00
-- url     : https://prove2.me/theorems/9e92e6ce-151b-5a11-9883-9ffeea11c8be
-- title:
--   Open: can canonical forms of fixed bounded degree be recognized in polynomial time?
-- statement:
--   The conjecture is that for each arbitrarily fixed $d\ge2$, one finite stack machine with one polynomial bound in total input length correctly decides, for every binary-vector table satisfying the three source code conventions, whether every pseudo-monomial in the canonical form has degree at most $d$. The code is not assumed to have low degree or to be inductively pierced.
-- source:
--   Ryan Curry, R. Amzi Jeffs, Nora Youngs, and Ziyu Zhao, Recognizing and Realizing Inductively Pierced Codes, Journal of Computational Geometry 14(1), 174-194 (2023), https://doi.org/10.20382/jocg.v14i1a7 ; published full text https://jocg.org/index.php/jocg/article/download/3956/3369 . Conjecture 26, Section 4, printed p.191 (PDF page 18); preprint arXiv:2207.06266v1 Conjecture 25. Include Conventions (1)-(3) from Section 1 as explicitly recalled at the start of Section 4. The degree d is fixed outside the existence of the machine. Input is the list of codewords, each a length-n binary vector, not a generating set of the ideal. This asserts bounded degree of every canonical pseudo-monomial, not existence of some bounded-width CNF representation.

import Definitions.hex_9d.hex_1b.Def_MOP_CanonicalDegree

open MindUploadOpen.ConvexCodes MindUploadOpen.CanonicalDegree

theorem MindUploadOpen.CanonicalDegree.fixed_degree_recognition_question
    (d : ℕ) (hd : 2 ≤ d) : PolynomialDegreeTest d := by sorry
