-- Prove2me | Theorems.hex_7d.hex_25.Thm_Algebra_units_quotient_constants_injective
-- name    : Algebra.units_quotient_constants_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:09.7309+00:00
-- url     : https://prove2.me/theorems/7d256843-2985-5ee8-b90f-eb4077eebb04
-- title:
--   An injective ring map induces an injection on units modulo constants
-- statement:
--   Let $a:k\to R$, $b:k\to S$ and $\rho:R\to S$ be ring maps with $\rho\circ a=b$ and $\rho$ injective. Then there is an injective group homomorphism $R^\times/a(k^\times)\to S^\times/b(k^\times)$ sending the class of $x$ to the class of $\rho(x)$.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5) and its proof, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_c8.Def_AlgebraicGeometry_ProjSpace

open Algebra
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

theorem Algebra.units_quotient_constants_injective
    (k R S : Type u) [hk : CommRing k] [hR : CommRing R] [hS : CommRing S]
    (rho : R →+* S) (a : k →+* R) (b : k →+* S)
    (hinj : Function.Injective rho) (hconst : rho.comp a = b) :
    ∃ phi : (Rˣ ⧸ (Units.map a.toMonoidHom).range) →*
        (Sˣ ⧸ (Units.map b.toMonoidHom).range),
      Function.Injective phi ∧
      ∀ x : Rˣ, phi (QuotientGroup.mk x) =
        QuotientGroup.mk ((Units.map rho.toMonoidHom) x) := by sorry
