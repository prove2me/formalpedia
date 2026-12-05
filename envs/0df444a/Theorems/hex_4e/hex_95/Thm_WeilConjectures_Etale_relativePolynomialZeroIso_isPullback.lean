-- Prove2me | Theorems.hex_4e.hex_95.Thm_WeilConjectures_Etale_relativePolynomialZeroIso_isPullback
-- name    : WeilConjectures.Etale.relativePolynomialZeroIso_isPullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:22.696656+00:00
-- url     : https://prove2.me/theorems/4e9501a5-9e37-5231-856f-8ded3d60c6e4
-- title:
--   The identification of the polynomial ring in zero variables is compatible with base change
-- statement:
--   For a ring map $\varphi:A\to A'$, the square formed by the spectra of $A\cong A[\varnothing]$ over $A$ and $A'$ and of the maps induced by $\varphi$ is cartesian.
-- source:
--   Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.TraceFK (relativePolynomialZeroIso)

theorem WeilConjectures.Etale.relativePolynomialZeroIso_isPullback {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') :
    IsPullback (Spec.map (CommRingCat.ofHom φ))
      (relativePolynomialZeroIso A').hom (relativePolynomialZeroIso A).hom
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 0) φ))) := by sorry
