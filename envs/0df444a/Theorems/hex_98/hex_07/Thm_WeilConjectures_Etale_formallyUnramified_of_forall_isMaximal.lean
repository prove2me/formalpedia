-- Prove2me | Theorems.hex_98.hex_07.Thm_WeilConjectures_Etale_formallyUnramified_of_forall_isMaximal
-- name    : WeilConjectures.Etale.formallyUnramified_of_forall_isMaximal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:09.571876+00:00
-- url     : https://prove2.me/theorems/98074565-84a6-520b-a9bd-a6e9b2fbfc15
-- title:
--   Formal unramifiedness can be checked at maximal ideals
-- statement:
--   If $A$ is unramified over $R$ at every maximal ideal of $A$, then $A$ is formally unramified over $R$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.7 (tag 02FM), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing Polynomial TensorProduct KaehlerDifferential

theorem WeilConjectures.Etale.formallyUnramified_of_forall_isMaximal {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (h : ∀ (m : Ideal A) [m.IsMaximal], Algebra.IsUnramifiedAt R m) :
    Algebra.FormallyUnramified R A := by sorry
