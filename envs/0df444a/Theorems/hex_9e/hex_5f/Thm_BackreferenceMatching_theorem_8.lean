-- Prove2me | Theorems.hex_9e.hex_5f.Thm_BackreferenceMatching_theorem_8
-- name    : BackreferenceMatching.theorem_8
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:15:58.971868+00:00
-- url     : https://prove2.me/theorems/9e5f1b2c-4196-53ff-bb7f-25f576ad3166
-- title:
--   Theorem 8. Near-linear matching for every one-use expression
-- statement:
--   Given a one-use expression $E$ and a word $w$, one uniform word-RAM algorithm decides whole-word membership in $2^{O(|E|^4)}n\log^2 n$ time, including preprocessing, where $n=|w|$. Different branches can read different variables. Every complete computation must use at most one read in total.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 8 (§1.1 and Appendices B–C). https://arxiv.org/html/2605.07289v1#Thmtheorem8

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem theorem_8 (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ (e : Expr q), BoundedUse 1 e → ∀ w : Word q,
        DecidesWithin p a q (regexInput e w) (Matches e w)
          (2 ^ (c * e.size^4) * (w.length + 1) * (logFactor w.length)^2) := by
  sorry

end BackreferenceMatching
