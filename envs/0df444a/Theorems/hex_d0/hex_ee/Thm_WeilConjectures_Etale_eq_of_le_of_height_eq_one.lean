-- Prove2me | Theorems.hex_d0.hex_ee.Thm_WeilConjectures_Etale_eq_of_le_of_height_eq_one
-- name    : WeilConjectures.Etale.eq_of_le_of_height_eq_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:46.305901+00:00
-- url     : https://prove2.me/theorems/d0eebe8a-9a4c-5642-b2f8-435e76222bdb
-- title:
--   A nonzero prime inside a height one prime equals it
-- statement:
--   In a domain, if $\mathfrak q\neq0$ and $\mathfrak q\subseteq\mathfrak p$ are primes with $\mathfrak p$ of height $1$, then $\mathfrak q=\mathfrak p$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing

theorem WeilConjectures.Etale.eq_of_le_of_height_eq_one {A : Type} [CommRing A] [IsDomain A] {q p : Ideal A}
    [q.IsPrime] [p.IsPrime] (hq : q ≠ ⊥) (hle : q ≤ p) (hp : p.height = 1) : q = p := by sorry
