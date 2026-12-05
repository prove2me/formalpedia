-- Prove2me | Theorems.hex_d7.hex_3a.Thm_WeilConjectures_HigherDirectImage_Curve_mem_range_of_not_isUnit_germ
-- name    : WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:35.78662+00:00
-- url     : https://prove2.me/theorems/d73ab531-e93f-5082-9422-138ee7b8a217
-- title:
--   Zeros of a local equation lie on the section
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. For $V$ affine and $\ker(\mathrm{secEval}_V)=(t)$, every $y\in V$ at which the germ of $t$ is not invertible lies on $\sigma(\operatorname{Spec}R)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_83.Def_WeilConjectures_HigherDirectImage_CurveSecEval

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} (c : X ⟶ Spec (.of R))
  (σ : Spec (.of R) ⟶ X)
variable {c σ}

theorem WeilConjectures.HigherDirectImage.Curve.mem_range_of_not_isUnit_germ (hσ : σ ≫ c = 𝟙 _) {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t})
    {y : X} (hy : y ∈ V) (hu : ¬ IsUnit (X.presheaf.germ V y hy t)) : y ∈ Set.range σ := by sorry
