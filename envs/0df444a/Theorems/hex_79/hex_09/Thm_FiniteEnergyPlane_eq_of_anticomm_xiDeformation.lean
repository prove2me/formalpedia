-- Prove2me | Theorems.hex_79.hex_09.Thm_FiniteEnergyPlane_eq_of_anticomm_xiDeformation
-- name    : FiniteEnergyPlane.eq_of_anticomm_xiDeformation
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T11:51:47.382491+00:00
-- url     : https://prove2.me/theorems/79090540-c269-569a-b0c0-fd65a34c9a79
-- title:
--   Linear maps anticommuting with a deformed structure on a contact plane are derivatives of the deformation
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be strictly star-shaped, $x\in S$, and $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$. Let $J_0,K$ be linear maps of $\mathbb{R}^4$ such that, on $\xi_x$, $J_0$ is a compatible complex structure ($J_0$ preserves $\xi_x$, $J_0^2=-1$, $\omega_0(v,J_0v)>0$ for $v\ne0$, $\omega_0(J_0v,J_0w)=\omega_0(v,w)$) and $K$ preserves $\xi_x$, $K^2=1$, $KJ_0=-J_0K$ and $\omega_0(Kv,w)=-\omega_0(v,Kw)$. Let $0\ne e\in\xi_x$ with $Ke=e$, let $b_1,b_2\in\mathbb{R}$, $a=\sqrt{1+b_1^2+b_2^2}$ and $J=J_0(a-b_1K-b_2J_0K)$.
--
--   If a linear map $A$ preserves $\xi_x$ and $AJv=-JAv$ for $v\in\xi_x$, then for every $v\in\xi_x$
--   $$A v=J_0\Big(\tfrac{b_1c_1+b_2c_2}{a}\,v-c_1Kv-c_2J_0Kv\Big),\qquad
--   c_1=\frac{\omega_0(J_0Ae-AJ_0e,\,J_0e)}{2\,\omega_0(e,J_0e)},\quad c_2=-\frac{\omega_0(J_0Ae-AJ_0e,\,e)}{2\,\omega_0(e,J_0e)} .$$
--
--   The right-hand side is the derivative of $(b_1,b_2)\mapsto J_0(a-b_1K-b_2J_0K)$ in the direction $(c_1,c_2)$, so the statement says that this two-parameter family is a submersion onto the space of maps tangent to the compatible structures at $J$, with an explicit right inverse.
--
--   **Formalization Note.** `V 1 = Fin 4 → ℝ`; all hypotheses are stated pointwise on $\xi_x$ with `IsInXi`; the conclusion is stated with `let` for $c_1,c_2$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- At a point `x ∈ S`, let `J₀` be compatible on `ξ_x`, `K` an involution of `ξ_x` anticommuting with
`J₀` and skew for `ω₀`, and `e ∈ ξ_x` a nonzero vector fixed by `K`. Let
`J = J₀ (√(1 + b₁² + b₂²) - b₁ K - b₂ J₀ K)`. Every linear map `A` preserving `ξ_x` and anticommuting
with `J` on `ξ_x` agrees on `ξ_x` with `J₀ ((b₁c₁ + b₂c₂)/√(1 + b₁² + b₂²) - c₁ K - c₂ J₀ K)` for the
explicit coefficients `c₁, c₂` below, which depend linearly on `A`. -/
theorem eq_of_anticomm_xiDeformation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) (J₀ K : V 1 →L[ℝ] V 1)
    (hJ₀ : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (J₀ v) ∧ J₀ (J₀ v) = -v ∧ (v ≠ 0 → 0 < omega0 v (J₀ v)) ∧
        omega0 (J₀ v) (J₀ w) = omega0 v w)
    (hK : ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
      IsInXi H x (K v) ∧ K (K v) = v ∧ K (J₀ v) = -(J₀ (K v)) ∧ omega0 (K v) w = -omega0 v (K w))
    {e : V 1} (he : IsInXi H x e) (he0 : e ≠ 0) (hKe : K e = e) (b₁ b₂ : ℝ) (A : V 1 →L[ℝ] V 1)
    (hA : ∀ v : V 1, IsInXi H x v → IsInXi H x (A v) ∧
      A (J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • v - (b₁ • K v + b₂ • J₀ (K v)))) =
        -(J₀ (Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2) • A v - (b₁ • K (A v) + b₂ • J₀ (K (A v))))))
    {v : V 1} (hv : IsInXi H x v) :
    let c₁ := omega0 (J₀ (A e) - A (J₀ e)) (J₀ e) / (2 * omega0 e (J₀ e))
    let c₂ := -omega0 (J₀ (A e) - A (J₀ e)) e / (2 * omega0 e (J₀ e))
    J₀ (((b₁ * c₁ + b₂ * c₂) / Real.sqrt (1 + b₁ ^ 2 + b₂ ^ 2)) • v -
      (c₁ • K v + c₂ • J₀ (K v))) = A v := by
  sorry

end FiniteEnergyPlane
