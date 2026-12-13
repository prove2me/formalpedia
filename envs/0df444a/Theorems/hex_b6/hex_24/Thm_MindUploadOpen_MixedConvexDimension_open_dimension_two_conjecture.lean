-- Prove2me | Theorems.hex_b6.hex_24.Thm_MindUploadOpen_MixedConvexDimension_open_dimension_two_conjecture
-- name    : MindUploadOpen.MixedConvexDimension.open_dimension_two_conjecture
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:25:27.398685+00:00
-- url     : https://prove2.me/theorems/b624b6f0-a92f-5976-82e4-eb27b7ea16be
-- title:
--   Open conjecture: is minimal open convex dimension 2 also minimal general convex dimension 2?
-- statement:
--   This is the conjecture that for every neural code, if the minimal dimension of an open convex realization is 2, then the minimal dimension of a general convex realization, with boundary inclusion arbitrary, is also 2.
-- source:
--   Megan K. Franke and Samuel Muthiah, Every Binary Code Can Be Realized by Convex Sets, arXiv:1711.03185v2, 27 April 2018, https://arxiv.org/html/1711.03185v2 . Conjecture 2; restated as Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Conjecture 2.1. This is not Conjecture 1 of Franke–Muthiah, its proposed endpoint perturbation procedure, or the converse implication.

import Definitions.hex_37.hex_f2.Def_MOP_MixedConvexDimension

noncomputable section
open MindUploadOpen.MixedConvexDimension

theorem MindUploadOpen.MixedConvexDimension.open_dimension_two_conjecture
    (n : ℕ) (C : Code n) (h : MinimalOpenConvexDimension n C 2) :
    MinimalConvexDimension n C 2 := by
  sorry
