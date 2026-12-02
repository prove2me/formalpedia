-- Prove2me | Theorems.hex_a3.hex_fd.Thm_BackreferenceMatching_normalization_machine
-- name    : BackreferenceMatching.normalization_machine
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:41:52.84356+00:00
-- url     : https://prove2.me/theorems/a3fdb94a-8d3b-58c4-9287-343f14639332
-- title:
--   Quartic word-RAM implementation of the one-use normalizer
-- statement:
--   For each finite alphabet, one fixed deterministic program takes the prefix encoding of any one-use expression $E$ and outputs the complete encoding of its explicitly constructed normal form in $O(|E|^4)$ instructions. The width is logarithmic in the encoded input size. This is the implementation obligation in the constructive part of Theorem 6.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, Theorem 6 and Appendix B. https://arxiv.org/html/2605.07289v1#A2

import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem normalization_machine (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), ∀ e : Expr q, BoundedUse 1 e →
      ∃ t, Lax808846.Ram.RunsTo (wordBits a ((exprCode e).length + q + 8)) p
        (exprCode e) (normalize e).code t ∧ t ≤ c*e.size^4 := by sorry

end BackreferenceMatching
