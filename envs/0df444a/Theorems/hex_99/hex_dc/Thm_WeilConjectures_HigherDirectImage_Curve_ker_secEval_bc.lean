-- Prove2me | Theorems.hex_99.hex_dc.Thm_WeilConjectures_HigherDirectImage_Curve_ker_secEval_bc
-- name    : WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:26:35.203237+00:00
-- url     : https://prove2.me/theorems/99dcfa55-dbcb-5798-802b-3ab7fbee4e88
-- title:
--   The local equation after base change to a field
-- statement:
--   Let $c:X\to\operatorname{Spec}R$ with a section $\sigma$; for an open $V\supseteq\sigma(\operatorname{Spec}R)$, `secEval σ V`: $\Gamma(X,V)\to R$ is evaluation along $\sigma$. Let $V$ be affine and $t\in\Gamma(X,V)$ with $\ker(\mathrm{secEval})=(t)$; let $\rho:\operatorname{Spec}L\to\operatorname{Spec}R$ ($L$ a field), $Y=X\times_RL$ with $g:Y\to X$, $\sigma_L$ the pulled-back section and $x=\sigma_L(\operatorname{Spec}L)$. Then $\ker(\mathrm{secEval}_{\sigma_L,g^{-1}V})=(g^*t)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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

theorem WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc {V : X.Opens} (hV : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)}
    (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    RingHom.ker (secEval (secBC hσ hP) (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV)) =
      Ideal.span {g.app V t} := by sorry
