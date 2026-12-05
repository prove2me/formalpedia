-- Prove2me | Theorems.hex_6d.hex_63.Thm_WeilConjectures_Etale_affineLineHigherExcision_hom_app
-- name    : WeilConjectures.Etale.affineLineHigherExcision_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:59:54.752899+00:00
-- url     : https://prove2.me/theorems/6d637a42-3c38-5f76-831c-b75c303bb776
-- title:
--   The excision isomorphism of the affine line is the natural map of Freitag–Kiehl II 1.9
-- statement:
--   For a ring $A$ and an abelian group $M$, the excision isomorphism $R^2(\iota_U,\pi)_!M\cong R^2\pi_*M$ for $\mathbb A^1_A\subset\mathbb P^1_A$ is the natural map $R^2f'_!\to R^2f_*$ of Freitag–Kiehl II 1.9.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.9, p. 140; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16, pp. 219–220. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_ab.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigherHeavy
import Mathlib
import Definitions.hex_67.hex_db.Def_WeilConjectures_Etale_AffineLineNaturalMap

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine

open WeilConjectures.PoincareDuality.TraceFK

theorem WeilConjectures.Etale.affineLineHigherExcision_hom_app (A : Type) [CommRing A] (M : Ab.{1}) :
    (affineLineHigherExcision A).hom.app M = affineLineNaturalMap A M := by sorry
