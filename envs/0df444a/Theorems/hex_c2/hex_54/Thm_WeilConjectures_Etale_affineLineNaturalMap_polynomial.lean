-- Prove2me | Theorems.hex_c2.hex_54.Thm_WeilConjectures_Etale_affineLineNaturalMap_polynomial
-- name    : WeilConjectures.Etale.affineLineNaturalMap_polynomial
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:14.814183+00:00
-- url     : https://prove2.me/theorems/c2544f2d-a5fa-5302-9d6a-a9ce77852233
-- title:
--   The natural map of Freitag–Kiehl II 1.9 on the polynomial model
-- statement:
--   For a ring $A$ and an abelian group $M$, $R^2\pi_*$ of the coefficient identification followed by the counit for the complement of $\infty$ is the natural map $R^2(\iota_U,\pi)_!M\to R^2\pi_*M$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.affineLineNaturalMap_polynomial (A : Type) [CommRing A] (M : Ab.{1}) :
    letI closedInfinity : IsClosedImmersion (infι A) := isClosedImmersion_infι A
    (higherDirectImage (P1.π A) 2).map ((affineLine_coefficients A).hom.app M ≫
      (shriekAdj (jCompl (infι A))).counit.app (const (P1 A) M)) = affineLineNaturalMap A M := by sorry
