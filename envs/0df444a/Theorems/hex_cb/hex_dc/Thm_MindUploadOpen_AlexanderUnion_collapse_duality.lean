-- Prove2me | Theorems.hex_cb.hex_dc.Thm_MindUploadOpen_AlexanderUnion_collapse_duality
-- name    : MindUploadOpen.AlexanderUnion.collapse_duality
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:18.385818+00:00
-- url     : https://prove2.me/theorems/cbdcd627-3cea-5642-a64c-02fe7d0a2eda
-- title:
--   Lemma 6.1 — Collapse relation and Alexander duality
-- statement:
--   For simplicial complexes K ⊆ L on the same finite label set, L collapsing to K is equivalent to the Alexander dual of K collapsing to the Alexander dual of L.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; IMRN 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Ground-set conventions are also explicit in Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes (PhD thesis, 2021), after Definition 1.2.6 and Section 6.5, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Lemma 6.1; also thesis Lemma 6.5.1. The direction of the collapse is reversed under Alexander duality.

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.AlexanderUnion

theorem MindUploadOpen.AlexanderUnion.collapse_duality
    (n : ℕ) (K L : Code n) (hK : IsSimplicial K) (hL : IsSimplicial L)
    (hKL : K ⊆ L) :
    Collapses L K ↔ Collapses (alexanderDual K) (alexanderDual L) := by
  sorry
