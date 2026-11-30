-- Prove2me | Theorems.hex_8f.hex_1b.Thm_LefebvreVariations_lebesgue_nagell_three
-- name    : LefebvreVariations.lebesgue_nagell_three
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:30:22.960124+00:00
-- url     : https://prove2.me/theorems/8f1b848b-1a11-5362-a3e4-ab17dfd0d909
-- title:
--   Lefebvre's variations, No. 301 — on a theme by Lebesgue and Nagell: the equation x^2 - 2 = y^3 has only the integer solutions x = ±1, y = -1
-- statement:
--   For integers $x,y$,
--   $$
--   x^{2}-2=y^{3}\iff (x=\pm 1\ \text{ and }\ y=-1).
--   $$
--
--   The Lebesgue–Nagell equation $x^2-2=y^p$ is conjectured to have only the trivial solutions $x=\pm1$, $y=-1$ for every odd prime $p$. The case $p=3$ is the Mordell curve $Y^2=X^3+2$ in the variables $(X,Y)=(y,x)$, whose only integral points are $(-1,\pm1)$. The reverse implication is the check $(\pm1)^2-2=-1=(-1)^3$.
--
--   **Formalization Note** `x y : ℤ`; the statement is the parent's biconditional with the odd prime `p` fixed to `3` (which is prime and odd). Integer powers, no coercions.
--
--   **Why this is a variation.** Variation on FCP.Diophantine.lebesgue_nagell (Open): the biconditional x^2 - 2 = y^p <-> (x = +-1 and y = -1) for odd primes p, played at p = 3, where it is the integral-point question for the Mordell curve Y^2 = X^3 + 2. It is the parent with p specialised to 3 (a formal special case); the parent remains open for p >= 5.
--    Note: the case p = 3 is classical (integral points of Y^2 = X^3 + 2, Euler/Mordell) and settled in the literature, although the parent is open on the platform for all odd primes.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Classical: integral points of the Mordell curve Y^2 = X^3 + 2 are (-1, +-1) only (L. J. Mordell, Diophantine Equations, Academic Press 1969, chapter on Y^2 = X^3 + k; cited from memory). Mathematically: Z[sqrt 2] is a UFD, x + sqrt 2 = unit * cube, which reduces to two cubic Thue equations. Checked numerically for -2 <= y <= 3*10^6: the only solutions are (x,y) = (+-1,-1).

import Mathlib

namespace LefebvreVariations

/-- The Lebesgue–Nagell equation x^2 - 2 = y^p for p = 3: the only integer solutions are x = ±1, y = -1 (Mordell curve Y^2 = X^3 + 2).
-/
theorem lebesgue_nagell_three (x y : ℤ) :
    x ^ 2 - 2 = y ^ 3 ↔ (x = 1 ∨ x = -1) ∧ y = -1 := by
  sorry

end LefebvreVariations
