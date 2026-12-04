-- Prove2me | Theorems.hex_cb.hex_16.Thm_PrimeEndings_ZetaBridge_real_char_neg_not_square
-- name    : PrimeEndings.ZetaBridge.real_char_neg_not_square
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T17:27:41.824218+00:00
-- url     : https://prove2.me/theorems/cb16a248-3fe1-571b-b1d3-1bbab4c3c37c
-- title:
--   Where the real character mod 10 is -1, there are no perfect squares
-- statement:
--   Here $\chi$ is a Dirichlet character modulo $10$ with values in $\mathbb{C}$, evaluated at the residue of $n$ in $\mathbb{Z}/10\mathbb{Z}$.
--
--   If $\chi^{2}=1$ and $\chi(n)=-1$, then $n$ is not a perfect square:
--   $$
--   \forall m\in\mathbb{N},\quad m^{2}\neq n .
--   $$
--
--   For a real character, $\chi(m^{2})=\chi(m)^{2}$ is $1$ or $0$, never $-1$. Together with the previous statement this is the character form of the classical fact that no square ends in $3$ or $7$; this sign pattern is behind the Chebyshev bias of primes toward the endings $3$ and $7$.
-- source:
--   Bridge between the accepted last-digit theorems PrimeEndings.Digits.* (pow_four_ending, primitive_roots_ten) and Dirichlet characters mod 10; classical: the unit group mod 10 is cyclic of order 4 (phi(10) = 4), see any text on Dirichlet characters, e.g. Apostol, Introduction to Analytic Number Theory, ch. 6

import Mathlib

namespace PrimeEndings.ZetaBridge
theorem real_char_neg_not_square (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (n : ℕ)
    (hn : χ (n : ZMod 10) = -1) : ∀ m : ℕ, m * m ≠ n := by sorry
end PrimeEndings.ZetaBridge
