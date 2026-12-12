-- Prove2me | Theorems.hex_70.hex_da.Thm_EisensteinOrientation_split_norm_square_equiv
-- name    : EisensteinOrientation.split_norm_square_equiv
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T10:57:14.004547+00:00
-- url     : https://prove2.me/theorems/70dabee6-fc0e-5209-b5b0-ecbdcb59234d
-- title:
--   An Eisenstein norm criterion for odd squarefree integers
-- statement:
--   Let $n$ be an odd squarefree integer coprime to $3$. The following conditions are equivalent.
--
--   1. Every prime divisor of $n$ is $1$ modulo $3$.
--   2. There are integers $a,b$ with $n=a^2-ab+b^2$.
--   3. The residue $-3$ is a square modulo $n$.
--
--   The quadratic form in the second condition is the Eisenstein norm of $a+b\zeta_3$. [Cox, *Primes of the Form* $x^2+ny^2$, §4A](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=94)
-- source:
--   Cubic symbol orientation barrier, Eisenstein orientation theorem (Lean handoff Y1). Classical splitting criterion: Cox, Primes of the Form x²+ny², §4A, https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=94

import Mathlib

theorem EisensteinOrientation.split_norm_square_equiv (n : ℕ) (hs : Squarefree n) (hn : Odd n) (h3 : ¬ 3 ∣ n) :
    let split := ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 1
    let represents := ∃ a b : ℤ, (n : ℤ) = a ^ 2 - a * b + b ^ 2
    (split ↔ represents) ∧ (split ↔ IsSquare (-3 : ZMod n)) := by sorry
