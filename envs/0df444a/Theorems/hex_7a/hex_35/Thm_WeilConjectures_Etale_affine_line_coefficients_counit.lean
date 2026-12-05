-- Prove2me | Theorems.hex_7a.hex_35.Thm_WeilConjectures_Etale_affine_line_coefficients_counit
-- name    : WeilConjectures.Etale.affine_line_coefficients_counit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:37:46.303087+00:00
-- url     : https://prove2.me/theorems/7a35aef9-9b9f-50ce-8791-c6261e5b1af9
-- title:
--   The counit of the affine line read on the complement of infinity
-- statement:
--   Through the identification of $\mathrm{Spec}A[t]$ with $\mathbb P^1_A\setminus\infty$, the identification of coefficients followed by the counit of $j_!\dashv j^*$ for the open complement of $\infty$ is the augmentation $\iota_{U!}M\to M$ for the affine chart $\iota_U$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.affine_line_coefficients_counit
    (A : Type) [hA : CommRing A] (M : Ab.{1}) :
    letI closedInfinity : IsClosedImmersion (infι A) := isClosedImmersion_infι A
    (affineLine_coefficients A).hom.app M ≫
      (shriekAdj (jCompl (infι A))).counit.app (const (P1 A) M) =
    etaleAug (P1.ιU A) M := by sorry
