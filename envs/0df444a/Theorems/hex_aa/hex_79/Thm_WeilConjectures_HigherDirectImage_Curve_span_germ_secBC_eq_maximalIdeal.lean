-- Prove2me | Theorems.hex_aa.hex_79.Thm_WeilConjectures_HigherDirectImage_Curve_span_germ_secBC_eq_maximalIdeal
-- name    : WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:35.118082+00:00
-- url     : https://prove2.me/theorems/aa798211-4a6b-57bd-8bd0-7d16833bd24f
-- title:
--   The pulled-back equation is a uniformizer
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. The germ at $x$ of $g^*t$ generates the maximal ideal of $\mathcal O_{Y,x}$.
-- source:
--   Stacks Project, chapter Divisors (chapter PDF compiled 2026-07-14), Lemma 23.8 (tag 067R), p. 54. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_85.Def_WeilConjectures_HigherDirectImage_CurveSecBC

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}
variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

theorem WeilConjectures.HigherDirectImage.Curve.span_germ_secBC_eq_maximalIdeal {V : X.Opens} (hV : IsAffineOpen V)
    (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)} (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    Ideal.span {Y.presheaf.germ (g ⁻¹ᵁ V) _ (secBCPt_mem hσ hP hσV) (g.app V t)} =
      maximalIdeal (Y.presheaf.stalk (secBCPt hσ hP)) := by sorry
