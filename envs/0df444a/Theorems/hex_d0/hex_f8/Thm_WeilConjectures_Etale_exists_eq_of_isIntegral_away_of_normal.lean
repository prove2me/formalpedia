-- Prove2me | Theorems.hex_d0.hex_f8.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_away_of_normal
-- name    : WeilConjectures.Etale.exists_eq_of_isIntegral_away_of_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:11.482785+00:00
-- url     : https://prove2.me/theorems/d0f84be6-9b4c-4a99-a0c3-c23384bb5003
-- title:
--   A ring with normal local rings is integrally closed in $T[1/y]$
-- statement:
--   Let $T$ have localizations at maximal ideals integrally closed domains and $y$ a nonzerodivisor. Every element of $T[1/y]$ integral over $T$ comes from $T$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.12 (tag 034M), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.exists_eq_of_isIntegral_away_of_normal {T Ty : Type} [CommRing T] [CommRing Ty]
    [Algebra T Ty] (y : T) [IsLocalization.Away y Ty] (hy : y ∈ nonZeroDivisors T)
    (hnorm : ∀ (P : Ideal T) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (x : Ty) (hx : IsIntegral T x) : ∃ t : T, algebraMap T Ty t = x := by sorry
