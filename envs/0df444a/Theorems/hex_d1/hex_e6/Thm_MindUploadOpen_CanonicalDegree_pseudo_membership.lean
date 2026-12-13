-- Prove2me | Theorems.hex_d1.hex_e6.Thm_MindUploadOpen_CanonicalDegree_pseudo_membership
-- name    : MindUploadOpen.CanonicalDegree.pseudo_membership
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:17:27.70809+00:00
-- url     : https://prove2.me/theorems/d1e67666-84d2-5cfe-b7c1-93978a34e25b
-- title:
--   Known result: correspondence between pseudo-monomial membership and forbidden firing patterns
-- statement:
--   For every finite neural code and disjoint index sets $s,t$, the corresponding pseudo-monomial belongs to the neural ideal if and only if there is no codeword containing $s$ and disjoint from $t$. The empty code and empty index sets are included.
-- source:
--   Ryan Curry, R. Amzi Jeffs, Nora Youngs, and Ziyu Zhao, Recognizing and Realizing Inductively Pierced Codes, Journal of Computational Geometry 14(1), 174-194 (2023), https://doi.org/10.20382/jocg.v14i1a7 ; published full text https://jocg.org/index.php/jocg/article/download/3956/3369 . Section 1, paragraph immediately after Definition 4, printed p.177, giving the known pseudo-monomial/receptive-field relation. Carina Curto, Vladimir Itskov, Alan Veliz-Cuba, and Nora Youngs, The Neural Ring: An Algebraic Tool for Analyzing the Intrinsic Structure of Neural Codes, Bulletin of Mathematical Biology 75(9), 1571-1611 (2013), arXiv:1212.4201v2, https://arxiv.org/html/1212.4201v2 . Sections 4.2 and 6.2 (the equality J_U=J_C(U) in the proof of Theorem 4.1). This is the codeword formulation, taking the stimulus space to be the code and U_i={c in C:i in c}; disjoint s,t exclude Boolean factors. The empty-code case is the direct indicator identity sum rho_c=1. This supporting result is known, not research-open.

import Definitions.hex_9d.hex_1b.Def_MOP_CanonicalDegree

open MindUploadOpen.ConvexCodes MindUploadOpen.CanonicalDegree

theorem MindUploadOpen.CanonicalDegree.pseudo_membership
    (n : ℕ) (C : Code n) (s t : Finset (Fin n)) (hst : Disjoint s t) :
    pseudo s t ∈ neuralIdeal C ↔
      ¬ ∃ c ∈ C, s ⊆ c ∧ Disjoint t c := by sorry
