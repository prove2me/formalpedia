-- Prove2me | Theorems.hex_7c.hex_ac.Thm_MindUploadOpen_LocalMinor_perfect_minor_question
-- name    : MindUploadOpen.LocalMinor.perfect_minor_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:40:07.220723+00:00
-- url     : https://prove2.me/theorems/7cac36e0-c3a0-593f-9257-1d05a4fb93a1
-- title:
--   Does a locally perfect neural code remain locally perfect after taking a minor?
-- statement:
--   The affirmative proposition of the question whether, for arbitrary finite neural codes C and D containing the empty set, if there is a surjective morphism from C to D and C is locally perfect, then D is also locally perfect.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 7.2.5, second question, positive formulation. Minor means a surjective proper-trunk-preserving morphism as in Definitions 3.1.1 and 4.1.1. No convex realization is assumed.

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion MindUploadOpen.LocalMinor

theorem MindUploadOpen.LocalMinor.perfect_minor_question
    (n m : ℕ) (C : Code n) (D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hminor : IsMinor D C) (hperfect : LocallyPerfect C) :
    LocallyPerfect D := by
  sorry
