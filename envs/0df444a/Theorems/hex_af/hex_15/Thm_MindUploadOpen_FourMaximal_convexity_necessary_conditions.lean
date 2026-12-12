-- Prove2me | Theorems.hex_af.hex_15.Thm_MindUploadOpen_FourMaximal_convexity_necessary_conditions
-- name    : MindUploadOpen.FourMaximal.convexity_necessary_conditions
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:52:18.023453+00:00
-- url     : https://prove2.me/theorems/af150817-5166-5a65-ba6c-a308310222e8
-- title:
--   Open convex neural codes have neither local obstructions nor wheels
-- statement:
--   An open convex neural code containing the empty codeword has neither local obstructions nor wheels. The number of maximal codewords is not restricted.
-- source:
--   Ahmed, Crepeau, Flores, Isekenegbe, Perez, Shiu, Convexity of Neural Codes with Four Maximal Codewords, arXiv:2510.20323v1 (23 October 2025), https://arxiv.org/html/2510.20323v1 . Known necessary conditions: Section 2.3.2 and Lemma 2.18(2).

import Definitions.hex_5e.hex_df.Def_MOP_FourMaximal

theorem MindUploadOpen.FourMaximal.convexity_necessary_conditions
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (h : MindUploadOpen.ConvexCodes.OpenConvex n C) :
    MindUploadOpen.FourMaximal.NoLocalObstructions C ∧
      ¬ MindUploadOpen.CodeWheels.HasWheel C := by
  sorry
