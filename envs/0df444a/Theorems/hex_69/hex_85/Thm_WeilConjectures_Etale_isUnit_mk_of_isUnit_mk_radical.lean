-- Prove2me | Theorems.hex_69.hex_85.Thm_WeilConjectures_Etale_isUnit_mk_of_isUnit_mk_radical
-- name    : WeilConjectures.Etale.isUnit_mk_of_isUnit_mk_radical
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:46.981408+00:00
-- url     : https://prove2.me/theorems/6985f5fc-b345-5338-8a28-73dd000a3098
-- title:
--   Units modulo $\sqrt I$ are units modulo $I$
-- statement:
--   If the class of $y$ is a unit in $R/\sqrt I$, then the class of $y$ is a unit in $R/I$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct

theorem WeilConjectures.Etale.isUnit_mk_of_isUnit_mk_radical {R : Type} [CommRing R] (I : Ideal R) (y : R)
    (h : IsUnit (Ideal.Quotient.mk I.radical y)) : IsUnit (Ideal.Quotient.mk I y) := by sorry
