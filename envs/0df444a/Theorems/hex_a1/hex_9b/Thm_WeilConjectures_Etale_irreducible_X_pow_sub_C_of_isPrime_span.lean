-- Prove2me | Theorems.hex_a1.hex_9b.Thm_WeilConjectures_Etale_irreducible_X_pow_sub_C_of_isPrime_span
-- name    : WeilConjectures.Etale.irreducible_X_pow_sub_C_of_isPrime_span
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:18.137968+00:00
-- url     : https://prove2.me/theorems/a19b6f37-7425-5bd7-a4c3-55ac72b873ae
-- title:
--   $X^n-\varpi$ is irreducible when $(\varpi)$ is prime
-- statement:
--   Let $D$ be a domain, $\varpi\neq0$ with $(\varpi)$ prime and $n>0$. Then $X^n-\varpi$ is irreducible in $D[X]$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial IsLocalRing

theorem WeilConjectures.Etale.irreducible_X_pow_sub_C_of_isPrime_span {D : Type} [CommRing D] [IsDomain D] (ϖ : D)
    (n : ℕ) (hn : 0 < n) (hprime : (Ideal.span {ϖ}).IsPrime) (h0 : ϖ ≠ 0) :
    Irreducible (X ^ n - C ϖ : D[X]) := by sorry
