-- Prove2me | Theorems.hex_cf.hex_61.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_of_reduces
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.either_of_reduces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:29.167868+00:00
-- url     : https://prove2.me/theorems/cf61d024-3c2e-40aa-8983-5f87e85d5c02
-- title:
--   A problem reducing to A and to B reduces to Either-Solution(A, B)
-- statement:
--   Let $S$, $A$, $B$ be search problems. If $S$ reduces in polynomial time to $A$ and also to $B$, then $S$ reduces in polynomial time to Either-Solution$(A,B)$.
--
--   Given an instance $s$ of $S$, map it to the pair $(f_A(s), f_B(s))$. A solution of the pair is a solution of $f_A(s)$ or of $f_B(s)$, and the corresponding answer map $g_A$ or $g_B$ turns it into a solution of $s$.
--
--   This is the easy direction of Proposition 3.1 of FGHS22 (Daskalakis–Papadimitriou): every problem in PPAD ∩ PLS reduces to Either-Solution(End-of-Line, Iter).
--
--   **Formalization Note** Reductions are the platform's Levin search reductions `SearchReduces` (Cook-machine polynomial-time instance and answer maps); Either-Solution is `EitherSolution`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 3.1.2, Proposition 3.1 (Daskalakis and Papadimitriou [21]), p. 14

import Mathlib
import Definitions.hex_2b.hex_28.Def_NetworkEquilibriumCLS_LinearNash_EitherSolution

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem either_of_reduces (S A B : SearchProblem) (hA : SearchReduces S A) (hB : SearchReduces S B) :
    SearchReduces S (EitherSolution A B) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
