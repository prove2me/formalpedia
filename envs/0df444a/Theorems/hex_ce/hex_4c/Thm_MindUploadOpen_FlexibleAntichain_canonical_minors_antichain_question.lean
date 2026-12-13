-- Prove2me | Theorems.hex_ce.hex_4c.Thm_MindUploadOpen_FlexibleAntichain_canonical_minors_antichain_question
-- name    : MindUploadOpen.FlexibleAntichain.canonical_minors_antichain_question
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:36:26.816247+00:00
-- url     : https://prove2.me/theorems/ce4c230e-d563-58f6-9d50-dcf565fd7652
-- title:
--   Do standard sunflower codes with the same parameters form a minor antichain?
-- statement:
--   The proposition is that if $m\ge2$ and two intersection-complete codes containing the empty word and all singletons have the same maximum weight $k$, and one of the standard sunflower codes built from them is a minor of the other, then the two are isomorphic as codes.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 7.3.7 in the antichain formulation for the canonical S_(E/min) representatives from Proposition 5.8.4 and Remark 5.8.5: E is intersection complete on m labels, contains every singleton and the empty word, and max word weight is k. All m>=2 and all possible k are in one goal. This is the affirmative branch of a question, not an attributed positive conjecture.

import Definitions.hex_ed.hex_88.Def_MOP_FlexibleAntichain

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial
open MindUploadOpen.FlexibleAntichain

theorem MindUploadOpen.FlexibleAntichain.canonical_minors_antichain_question
    (m k : ℕ) (hm : 2 ≤ m) (C D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hCclosed : IntersectionComplete C) (hDclosed : IntersectionComplete D)
    (hCsingle : ∀ i : Fin m, {i} ∈ C)
    (hDsingle : ∀ i : Fin m, {i} ∈ D)
    (hCweight : MaxWeight C k) (hDweight : MaxWeight D k)
    (hminor : IsMinor (singletonSunflower C) (singletonSunflower D)) :
    CodeIsomorphic (singletonSunflower C) (singletonSunflower D) := by
  sorry
