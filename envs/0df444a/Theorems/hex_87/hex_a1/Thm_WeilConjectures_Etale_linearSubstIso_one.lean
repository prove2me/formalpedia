-- Prove2me | Theorems.hex_87.hex_a1.Thm_WeilConjectures_Etale_linearSubstIso_one
-- name    : WeilConjectures.Etale.linearSubstIso_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:49.74927+00:00
-- url     : https://prove2.me/theorems/87a1d3d2-d24e-59bc-9df8-f7d109e03e2e
-- title:
--   The linear substitution of the identity matrix is the identity
-- statement:
--   For a ring $R$ and $d$, the automorphism of $\mathbb A^d_R$ given by the identity matrix is the identity.
-- source:
--   Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.linearSubstIso_one (R : Type) [CommRing R] (d : ℕ) :
    linearSubstIso R d 1 = Iso.refl _ := by sorry
