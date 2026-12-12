-- Prove2me | Theorems.hex_7b.hex_59.Thm_MindUploadOpen_CodeWheels_rim_max_intersection_conjecture
-- name    : MindUploadOpen.CodeWheels.rim_max_intersection_conjecture
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:45:19.223083+00:00
-- url     : https://prove2.me/theorems/7b599886-e27b-5e33-a514-dd758b335b0f
-- title:
--   Can the rim of a wheel be chosen from intersections of maximal codewords?
-- statement:
--   The conjecture is that a neural code containing the empty codeword and having a wheel also has a wheel whose rim is a nonempty intersection of two or more distinct maximal codewords. A wheel different from the original may be chosen.
-- source:
--   Ruys de Perez, Matusevich, Shiu, Wheels: A new criterion for non-convexity of neural codes, Advances in Applied Mathematics 150 (2023), 102567. https://arxiv.org/html/2108.04995v2 . Continued as conjectures in Ahmed et al. (2025), Remark 3.25: https://arxiv.org/html/2510.20323v1 . Conjecture 5.10(ii). The conclusion may replace all four components of the witness; maximal-intersection faces are nonempty intersections of at least two distinct maximal codewords.

import Definitions.hex_64.hex_d5.Def_MOP_CodeWheels

theorem MindUploadOpen.CodeWheels.rim_max_intersection_conjecture
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (h : MindUploadOpen.CodeWheels.HasWheel C) :
    ∃ s₁ s₂ s₃ t : Finset (Fin n),
      MindUploadOpen.CodeWheels.Wheel C s₁ s₂ s₃ t ∧
      MindUploadOpen.CodeWheels.MaxIntersectionFace C t := by
  sorry
