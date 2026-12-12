-- Prove2me | Theorems.hex_b5.hex_73.Thm_FiniteEnergyPlane_isCompatibleXiStructure_xiDeformation
-- name    : FiniteEnergyPlane.isCompatibleXiStructure_xiDeformation
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T11:51:41.845103+00:00
-- url     : https://prove2.me/theorems/b57350de-55b2-5388-ad70-bdf16821bdf1
-- title:
--   Deforming a compatible structure on the contact planes by an antilinear involution field gives compatible structures
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ with contact planes $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$, let $J_0$ be a smooth $d\lambda_0$-compatible complex structure on $\xi$, and let $K$ be a smooth field of linear maps of $\mathbb{R}^4$ such that for every $x\in S$ and $v,w\in\xi_x$:
--   $$K(x)v\in\xi_x,\quad K(x)^2v=v,\quad K(x)J_0(x)v=-J_0(x)K(x)v,\quad \omega_0(K(x)v,w)=-\omega_0(v,K(x)w).$$
--   Then for all smooth functions $b_1,b_2:\mathbb{R}^4\to\mathbb{R}$ the field
--   $$J(x)=J_0(x)\Big(\sqrt{1+b_1(x)^2+b_2(x)^2}\;\mathrm{id}-b_1(x)K(x)-b_2(x)J_0(x)K(x)\Big)$$
--   is again a smooth $d\lambda_0$-compatible complex structure on $\xi$: it preserves $\xi$, squares to $-1$ there, satisfies $\omega_0(v,Jv)>0$ for $0\ne v\in\xi_x$, and preserves $\omega_0$ on $\xi$.
--
--   This gives a two-real-parameter (pointwise) family of compatible structures through $J_0$ that is defined for all values of the parameters, with no smallness condition.
--
--   **Formalization Note.** `V 1 = Fin 4 → ℝ`; compatibility is `IsCompatibleXiStructure` from `Definitions.Def_FiniteEnergyPlane_Setting`. $J$ is written with `ContinuousLinearMap` composition `∘L` and `ContinuousLinearMap.id`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Let `J₀` be a compatible complex structure on `ξ` and `K` a smooth field which on `ξ_x`, `x ∈ S`,
is an involution anticommuting with `J₀` and skew for `ω₀`. Then for all smooth functions
`b₁, b₂`, the field `J₀ (√(1 + b₁² + b₂²) - b₁ K - b₂ J₀ K)` is again a compatible complex structure
on `ξ`. -/
theorem isCompatibleXiStructure_xiDeformation (H : V 1 → ℝ) (J₀ K : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (hKs : ContDiff ℝ ∞ K)
    (hK : ∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
        omega0 (K x v) w = -omega0 v (K x w))
    (b₁ b₂ : V 1 → ℝ) (hb₁ : ContDiff ℝ ∞ b₁) (hb₂ : ContDiff ℝ ∞ b₂) :
    IsCompatibleXiStructure H (fun x => J₀ x ∘L
      (Real.sqrt (1 + b₁ x ^ 2 + b₂ x ^ 2) • ContinuousLinearMap.id ℝ (V 1) -
        (b₁ x • K x + b₂ x • (J₀ x ∘L K x)))) := by
  sorry

end FiniteEnergyPlane
