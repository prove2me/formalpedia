-- Prove2me | Theorems.hex_67.hex_ba.Thm_BackreferenceMatching_theorem_6
-- name    : BackreferenceMatching.theorem_6
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:15:33.370435+00:00
-- url     : https://prove2.me/theorems/67baccf1-9b32-52b4-b528-72d982b4d583
-- title:
--   Theorem 6. A quartic-time normal form for one-use expressions
-- statement:
--   Given a one-use expression $E$ of size $m$, construct in $O(m^4)$ time one ordinary expression and a list of $K=O(m^2)$ ABCBD branches whose union accepts exactly the words matched by $E$. The ordinary expression and each $A_i,C_i$ have size $O(m^2)$. Each $B_i,D_i$ has size $O(m)$.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 6 (Appendix B). https://arxiv.org/html/2605.07289v1#Thmtheorem6

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms

namespace BackreferenceMatching

theorem theorem_6 (q : ℕ) :
    ∃ (p : Program) (a c : ℕ), 0 < c ∧
      ∀ e : Expr q, BoundedUse 1 e → NormalizesWithin p a c e := by
  sorry

end BackreferenceMatching
