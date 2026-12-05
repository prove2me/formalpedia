-- Prove2me | Theorems.hex_55.hex_b4.Thm_WeilConjectures_HigherDirectImage_Curve_isUnit_germAt_of_mem
-- name    : WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:30.789921+00:00
-- url     : https://prove2.me/theorems/55b4b7ec-6bc3-548c-9358-f3e5b9cdbbb0
-- title:
--   Germs of a unit on an intersection
-- statement:
--   If $t\in\Gamma(V)$ is invertible on $U\times_XV$, its germ at every point of $U\cap V$ is invertible.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_bb.Def_WeilConjectures_HigherDirectImage_CurveDivGerm

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}
variable [IsIntegral X]
omit [IsIntegral X]

theorem WeilConjectures.HigherDirectImage.Curve.isUnit_germAt_of_mem (U V : X.Opens) (t : Γ(V.toScheme, ⊤))
    (ht : IsUnit ((mvInterToV U V).appTop t)) {y : X} (hyU : y ∈ U) (hyV : y ∈ V) :
    IsUnit (germAt V t y hyV) := by sorry
