-- Prove2me | Theorems.hex_a6.hex_1b.Thm_QEDE139Steps_exists_least_odd
-- name    : QEDE139Steps.exists_least_odd
-- status  : Proved
-- author  : @entmoot
-- created : 2026-12-12T02:02:51.011309+00:00
-- url     : https://prove2.me/theorems/a61bfb71-03eb-5c9a-bd3a-d41e27a7743b
-- title:
--   Least odd unit fraction below a positive rational
-- statement:
--   Let $y$ be a positive rational number. Then there is a least odd positive integer $n$ with $1/n \le y$. In other words, the set of odd positive integers $m$ satisfying $1/m \le y$ has a smallest element.
--
--   This is the existence part of the greedy choice used in the odd greedy expansion of a positive rational. It guarantees that each greedy step is well defined.
--
--   **Formalization Note** The predicate `IsLeastOdd n y` is defined in `Def_QED_E139`. It says that $n$ is odd, that $1/n \le y$, and that $n \le m$ for every odd $m$ with $1/m \le y$.
-- source:
--   Auxiliary lemma for QED-E139, https://floration.github.io/QED/#QED-E139. Not taken from a published reference; formalized by the submitter for use in the odd greedy expansion.

import Mathlib
import Definitions.hex_2e.hex_c9.Def_QED_E139

namespace QEDE139Steps
theorem exists_least_odd (y : ℚ) (hy : 0 < y) : ∃ n, OpenProblems.QEDE139.IsLeastOdd n y := by sorry
end QEDE139Steps
