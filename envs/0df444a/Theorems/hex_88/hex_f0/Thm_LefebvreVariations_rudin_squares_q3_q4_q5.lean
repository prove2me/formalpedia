-- Prove2me | Theorems.hex_88.hex_f0.Thm_LefebvreVariations_rudin_squares_q3_q4_q5
-- name    : LefebvreVariations.rudin_squares_q3_q4_q5
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:33:47.591879+00:00
-- url     : https://prove2.me/theorems/88f05687-a07c-5971-87d0-c8bf2483e41d
-- title:
--   Lefebvre's variations, No. 321 — on a theme by González-Jiménez and Xarles: the maximal number of squares in 3, 4 and 5 terms of an arithmetic progression is 3, 3 and 4
-- statement:
--   $$Q(3)=3,\qquad Q(4)=3,\qquad Q(5)=4 .$$
--
--   For $N\ge1$, $Q(N)$ is the largest number of perfect squares among the first $N$ terms $a, a+q, \dots, a+(N-1)q$ of an arithmetic progression with $q\neq0$ (integers $a,q$; $0$ counts as a square). Rudin's conjecture bounds $Q(N)$ for all $N$. Here are the first values: three squares occur in $1,25,49$; four consecutive squares never occur (Fermat), so $Q(4)=3$; and five terms can hold four squares, as in $49,169,289,409,529$ which contains $7^2,13^2,17^2,23^2$, while five squares would contain four consecutive ones.
--
--   **Formalization Note** The statement uses the definitions of the platform problem \`RudinSquares.theorem1\` (\`Def_RudinSquares_Defs\`): \`Q N = sSup {c | ∃ q a : ℤ, q ≠ 0 ∧ Qap N q a = c}\`, where \`Qap N q a\` counts the \`n < N\` with \`q*n+a\` a square in ℤ.
--
--   **Why this is a variation.** This is the first non-trivial block of values of Q(N), the function at the heart of the open Rudin-type problem RudinSquares.theorem1 (which concerns N from 6 to 52), in the parent's own definitions; the platform problems Q(6)..Q(11) start where this stops. Q(4)=3 is Fermat's theorem and Q(5)=4 follows from it by one extra term, with the explicit 5-term progression. No formal link to the parent is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Fermat and Euler (no four squares in arithmetic progression; classical, cited from memory); W. Rudin's conjecture on squares in arithmetic progressions, and E. Gonzalez-Jimenez, X. Xarles, 'On a conjecture of Rudin on squares in arithmetic progressions', LMS J. Comput. Math. 17 (2014), 58-76 (citation checked by web search; they prove the conjecture for 6 <= N <= 52). Checked here: 1, 25, 49 and 49, 169, 289, 409, 529 (squares 7^2, 13^2, 17^2, 23^2); a brute-force search over |q| <= 300, |a| <= 600 gives Q(3)=3, Q(4)=3, Q(5)=4, and no 4 squares in arithmetic progression among the first 4000 squares.

import Mathlib
import Definitions.hex_2f.hex_ef.Def_RudinSquares_Defs

set_option autoImplicit false

namespace LefebvreVariations

open RudinSquares in
/-- Rudin's conjecture on squares in arithmetic progressions, first values of `Q(N)`, the maximal number of squares among the first `N` terms of a non-constant arithmetic progression: `Q(3) = 3` (for instance `1, 25, 49`), `Q(4) = 3` (Fermat: four squares are never in arithmetic progression) and `Q(5) = 4` (the progression `49, 169, 289, 409, 529` contains `7², 13², 17², 23²`). Same definition of `Q` as the platform problem `RudinSquares.theorem1`.
Source: Fermat and Euler (no four squares in arithmetic progression); W. Rudin's conjecture; E. González-Jiménez and X. Xarles, "On a conjecture of Rudin on squares in arithmetic progressions", LMS J. Comput. Math. 17 (2014), 58–76 (cited from memory). -/
theorem rudin_squares_q3_q4_q5 : Q 3 = 3 ∧ Q 4 = 3 ∧ Q 5 = 4 := by
  sorry

end LefebvreVariations
