-- Prove2me | Theorems.hex_7e.hex_1c.Thm_MindUploadOpen_FourMaximal_jeffs_four_maximal_conjecture
-- name    : MindUploadOpen.FourMaximal.jeffs_four_maximal_conjecture
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:52:38.10697+00:00
-- url     : https://prove2.me/theorems/7e1c66d4-9824-5e55-9899-cc684a2eee07
-- title:
--   Jeffs' conjecture for at most four maximal codewords
-- statement:
--   The conjecture is that a neural code containing the empty codeword, with at most four maximal codewords and neither local obstructions nor wheels, has an open convex realization.
-- source:
--   Ahmed, Crepeau, Flores, Isekenegbe, Perez, Shiu, Convexity of Neural Codes with Four Maximal Codewords, arXiv:2510.20323v1 (23 October 2025), https://arxiv.org/html/2510.20323v1 . Conjecture 1.1, sufficient direction. Section 4 lists the remaining unresolved cases. No fixed ambient dimension or upper bound on the number of neurons is imposed.

import Definitions.hex_5e.hex_df.Def_MOP_FourMaximal

theorem MindUploadOpen.FourMaximal.jeffs_four_maximal_conjecture
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (hmax : MindUploadOpen.FourMaximal.MaximalCountAtMost C 4)
    (hlocal : MindUploadOpen.FourMaximal.NoLocalObstructions C)
    (hwheel : ¬ MindUploadOpen.CodeWheels.HasWheel C) :
    MindUploadOpen.ConvexCodes.OpenConvex n C := by
  sorry
