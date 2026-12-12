-- Prove2me | Theorems.hex_57.hex_f2.Thm_FiniteEnergyPlane_exists_contDiff_xiConjugation
-- name    : FiniteEnergyPlane.exists_contDiff_xiConjugation
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T11:48:13.024893+00:00
-- url     : https://prove2.me/theorems/57f20063-7176-5fc5-ae7e-4012a05b9d8b
-- title:
--   A smooth antilinear omega-skew involution of the contact planes with a smooth fixed section
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi_x=\ker\lambda_0(x)\cap\ker dH(x)$, and let $J_0$ be a smooth $d\lambda_0$-compatible complex structure on $\xi$. Then there are a smooth field $x\mapsto K(x)$ of linear maps of $\mathbb{R}^4$ and a smooth vector field $e$ on $\mathbb{R}^4$ such that for every $x\in S$:
--   * $e(x)\in\xi_x$, $e(x)\neq0$ and $K(x)e(x)=e(x)$;
--   * $K(x)$ maps $\xi_x$ into itself, and for all $v,w\in\xi_x$:
--   $$K(x)^2v=v,\qquad K(x)J_0(x)v=-J_0(x)K(x)v,\qquad \omega_0(K(x)v,w)=-\omega_0(v,K(x)w).$$
--
--   So $K$ is a smooth real structure on the complex line bundle $(\xi,J_0)$ that is anti-symplectic, together with a smooth nowhere-vanishing section of its fixed line. Together with $J_0$ it gives a smooth global frame in which $J_0$-antilinear endomorphisms of $\xi$ are complex multiples of $K$.
--
--   **Formalization Note.** `V 1 = Fin 4 → ℝ`; `IsCompatibleXiStructure`, `IsInXi`, `energySurface`, `omega0` are from `Definitions.Def_FiniteEnergyPlane_Setting`. $K$ and $e$ are defined on all of $\mathbb{R}^4$ and smooth there; the algebraic conditions are only required on $S$ and on $\xi$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- For a compatible complex structure `J₀` on the contact planes `ξ` of a strictly star-shaped level
`S ⊂ ℝ⁴` there are a smooth field `K` of linear maps and a smooth vector field `e` such that, at every
`x ∈ S`, `e x` is a nonzero vector of `ξ_x` fixed by `K x`, and `K x` restricts to an involution of
`ξ_x` that anticommutes with `J₀ x` and is skew for `ω₀`. -/
theorem exists_contDiff_xiConjugation (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (K : V 1 → V 1 →L[ℝ] V 1) (e : V 1 → V 1), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ e ∧
      ∀ x ∈ energySurface H, IsInXi H x (e x) ∧ e x ≠ 0 ∧ K x (e x) = e x ∧
        ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (K x v) ∧ K x (K x v) = v ∧ K x (J₀ x v) = -(J₀ x (K x v)) ∧
            omega0 (K x v) w = -omega0 v (K x w) := by
  sorry

end FiniteEnergyPlane
