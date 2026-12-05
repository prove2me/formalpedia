-- Prove2me | Theorems.hex_73.hex_44.Thm_WeilConjectures_Etale_exists_generator_of_prime_over_ne_map_C
-- name    : WeilConjectures.Etale.exists_generator_of_prime_over_ne_map_C
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:14.757194+00:00
-- url     : https://prove2.me/theorems/7344b93e-27a1-5d1f-8e13-333e87237f61
-- title:
--   Primes of $R[X]$ over $\mathfrak p$ other than $\mathfrak pR[X]$
-- statement:
--   Let $\mathfrak q\neq\mathfrak pR[X]$ be a prime of $R[X]$ over $\mathfrak p$. There is $g\in\mathfrak q$ such that every $f\in\mathfrak q$ satisfies $sf\in\mathfrak pR[X]+(g)$ for some $s\notin\mathfrak p$, and $\mathfrak q$ is maximal among primes over $\mathfrak p$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open Polynomial
variable {R : Type} [CommRing R]

theorem WeilConjectures.Etale.exists_generator_of_prime_over_ne_map_C (p : Ideal R) [p.IsPrime] (q : Ideal R[X])
    [q.IsPrime] (hq : q.comap C = p) (hne : q ≠ p.map C) :
    ∃ g ∈ q, (∀ f ∈ q, ∃ s : R, s ∉ p ∧ C s * f ∈ p.map C ⊔ Ideal.span {g}) ∧
      ∀ (q' : Ideal R[X]) [q'.IsPrime], q ≤ q' → q'.comap C = p → q' = q := by sorry
