-- Prove2me | Theorems.hex_6d.hex_a6.Thm_WeilConjectures_Etale_CurveCd_smooth_fromNormalization_of_integral
-- name    : WeilConjectures.Etale.CurveCd.smooth_fromNormalization_of_integral
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:12.569489+00:00
-- url     : https://prove2.me/theorems/6da65aa1-282c-5dbf-9c47-0e14c6d2d33a
-- title:
--   Normalizing into a normal integral scheme gives a smooth curve over an algebraically closed field
-- statement:
--   Let $K$ be algebraically closed, $c:Z\to\operatorname{Spec}K$ proper with $\dim Z\le 1$, $W$ an integral scheme whose local rings are integrally closed, and $f:W\to Z$ quasi-compact, quasi-separated and locally of finite type. Then the composite of the normalization of $Z$ in $W$ with $c$ is smooth.
-- source:
--   Standard fact (a normal scheme of dimension at most one, of finite type over an algebraically closed field, is smooth); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]
variable {Z : Scheme.{0}} (c : Z ⟶ Spec (.of K)) [IsProper c]

theorem WeilConjectures.Etale.CurveCd.smooth_fromNormalization_of_integral {W : Scheme.{0}} [IsIntegral W] (f : W ⟶ Z)
    [QuasiCompact f] [QuasiSeparated f] [LocallyOfFiniteType f]
    (hW : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) (hdim : topologicalKrullDim Z ≤ 1) :
    Smooth (f.fromNormalization ≫ c) := by sorry
