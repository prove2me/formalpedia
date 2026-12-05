-- Prove2me | Theorems.hex_a7.hex_da.Thm_Algebra_FiniteType_exists_algEquiv_localization_away_of_fractionRing
-- name    : Algebra.FiniteType.exists_algEquiv_localization_away_of_fractionRing
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:02:56.013616+00:00
-- url     : https://prove2.me/theorems/a7dabd9b-bbd0-5a1b-9868-05b18adbb5a2
-- title:
--   Finitely generated domains with isomorphic fraction fields have isomorphic localizations
-- statement:
--   Let $B$, $B'$ be finitely generated $A$-algebras which are domains, with an $A$-algebra isomorphism $\operatorname{Frac}B\cong\operatorname{Frac}B'$. There are nonzero $b\in B$, $b'\in B'$ with $B_b\cong B'_{b'}$ as $A$-algebras.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 51.7 (tag 0552), p. 129. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem Algebra.FiniteType.exists_algEquiv_localization_away_of_fractionRing
    {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [IsDomain B] [IsDomain B']
    [Algebra A B] [Algebra A B'] [Algebra.FiniteType A B] [Algebra.FiniteType A B']
    (e : FractionRing B ≃ₐ[A] FractionRing B') :
    ∃ (b : B) (b' : B'), b ≠ 0 ∧ b' ≠ 0 ∧
      Nonempty (Localization.Away b ≃ₐ[A] Localization.Away b') := by sorry
