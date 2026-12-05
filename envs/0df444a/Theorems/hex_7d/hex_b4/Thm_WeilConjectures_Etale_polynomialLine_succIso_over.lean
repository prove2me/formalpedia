-- Prove2me | Theorems.hex_7d.hex_b4.Thm_WeilConjectures_Etale_polynomialLine_succIso_over
-- name    : WeilConjectures.Etale.polynomialLine_succIso_over
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:23.30961+00:00
-- url     : https://prove2.me/theorems/7db482d5-fa8b-53fa-bed0-2f27351a853b
-- title:
--   Compatibility of the two presentations of the affine line over $R$
-- statement:
--   For a commutative ring $R$, the composite $\mathbb A^1_R=\operatorname{Spec}R[T]\cong\operatorname{Spec}R[x_1]\to\operatorname{Spec}R$ equals the inclusion of $\mathbb A^1_R$ in $\mathbb P^1_R$ followed by the projection.
-- source:
--   Identity of polynomial presentations. No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.polynomialLine_succIso_over (R : Type) [CommRing R] :
    (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toRingHom)) ≫
        (relativePolynomialSuccIso R 0).hom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin 1) R))) = P1.ιU R ≫ P1.π R := by sorry
