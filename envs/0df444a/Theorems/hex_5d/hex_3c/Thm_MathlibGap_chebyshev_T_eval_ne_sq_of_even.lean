-- Prove2me | Theorems.hex_5d.hex_3c.Thm_MathlibGap_chebyshev_T_eval_ne_sq_of_even
-- name    : MathlibGap.chebyshev_T_eval_ne_sq_of_even
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-29T23:47:26.71027+00:00
-- url     : https://prove2.me/theorems/5d3c709a-8f4f-53d4-b1ee-d9a7ad03971e
-- title:
--   $T_n(a)$ is never an even perfect square for $a, n > 1$
-- statement:
--   Let $T_n$ be the Chebyshev polynomial of the first kind, let $a > 1$ be an integer and let $n > 1$ be a natural number. Then $T_n(a)$ is not the square of an even integer: for every even integer $x$,
--
--   $$T_n(a) \neq x^2.$$
--
--   For $D = a^2 - 1$ the numbers $T_n(a)$ are the first coordinates of the solutions of the Pell equation $v^2 - D u^2 = 1$, whose fundamental solution is $(a, 1)$. The statement is therefore the case of even $x$ and $D = a^2 - 1$ of a theorem that goes back to Ljunggren (1942) and that Cohn (1997) states as follows: the only possible solutions of $x^4 - D y^2 = 1$ are $x^2 = a$ and $x^2 = 2a^2 - 1$, where $a$ is the first coordinate of the fundamental solution. The second value is odd.
-- source:
--   J. H. E. Cohn, The Diophantine equation x^4 - Dy^2 = 1, II, Acta Arithmetica 78 (1997), 401-403, Theorem on p. 401 with D = a^2 - 1 (restricted to even x), http://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7847.pdf; W. Ljunggren, Uber die Gleichung x^4 - Dy^2 = 1, Arch. Math. Naturv. 45 (5) (1942), 61-70

import Mathlib

theorem MathlibGap.chebyshev_T_eval_ne_sq_of_even (a : ℤ) (ha : 1 < a) (n : ℕ) (hn : 1 < n) (x : ℤ) (hx : Even x) :
    (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval a ≠ x ^ 2 := by sorry
