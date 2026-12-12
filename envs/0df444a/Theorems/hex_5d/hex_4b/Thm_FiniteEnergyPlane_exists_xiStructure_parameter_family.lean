-- Prove2me | Theorems.hex_5d.hex_4b.Thm_FiniteEnergyPlane_exists_xiStructure_parameter_family
-- name    : FiniteEnergyPlane.exists_xiStructure_parameter_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T10:14:56.189184+00:00
-- url     : https://prove2.me/theorems/5d4b47a8-bf34-5a45-a0c8-5ffcab055f88
-- title:
--   A separable Banach family of compatible structures on $\xi$ converging to $J_0$ in every $C^k$, with dense parameter derivatives
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$ and $\omega_0$ the standard symplectic form, and let $J_0$ be a smooth $d\lambda_0$-compatible complex structure on $\xi$ over $S$. Then there are a separable real Banach space $\Lambda$, a family $p\mapsto J_p$ ($p\in\Lambda$) of maps $\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ and $\delta>0$ such that:
--
--   1. $J_p$ is a smooth $d\lambda_0$-compatible complex structure on $\xi$ over $S$ whenever $\|p\|<\delta$;
--   2. $J_p\to J_0$ in every $C^k(S)$ as $p\to0$: for all $k\ge0$ and $\eta>0$ there is $r>0$ such that, for $\|p\|<r$, all derivatives of $J_p-J_0$ of order at most $k$ have norm at most $\eta$ at every point of $S$;
--   3. $(p,y)\mapsto J_p(y)$ is $C^\infty$ on $\Lambda\times\mathbb{R}^4$;
--   4. the parameter derivatives are dense among the infinitesimal compatible deformations. Let $\|p\|<\delta$, and let $A:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ be smooth and tangent to the compatible structures at $J_p$: for every $x\in S$ and $v,w\in\xi_x$, $A(x)v\in\xi_x$, $A(x)J_p(x)v=-J_p(x)A(x)v$, and $\omega_0(A(x)v,J_p(x)w)+\omega_0(J_p(x)v,A(x)w)=0$. Then for every $\varepsilon>0$ there is $q\in\Lambda$ with
--   $$\big|\partial_qJ_p(x)\,v-A(x)v\big|\le\varepsilon|v|\qquad\text{for all }x\in S,\ v\in\xi_x,$$
--   where $\partial_qJ_p(x)$ is the derivative of $p'\mapsto J_{p'}(x)$ at $p$ in the direction $q$.
--
--   Role: a Banach parameter space of compatible structures near $J_0$ for generic-transversality arguments in the symplectization of $S$. It supplies the perturbations used for Theorem 1.15 of Hofer–Wysocki–Zehnder (1999), `FiniteEnergyPlane.exists_fredholm_cover_puncturedDisk`, and does not refer to any holomorphic curve.
--
--   **Formalization Note** Compatibility is `IsCompatibleXiStructure` (smoothness on all of $\mathbb{R}^4$, and the conditions on $\xi_x$, $x\in S$); $\xi_x$ is `IsInXi H x`, $\omega_0$ is `omega0`, and $C^k(S)$-closeness is `IsXiClose`. The Banach space is a type in `Type` with Mathlib's `NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace` and `TopologicalSpace.SeparableSpace`. Smoothness in item 3 is `ContDiff ℝ ∞` of `(p, y) ↦ J p y`, and $\partial_qJ_p(x)$ is `fderiv ℝ (fun p' => J p' x) p q`. Only the values of the operators on $\xi_x$ enter item 4; $A$ is unconstrained off $S$ and on vectors outside $\xi$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11; D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A separable Banach space of perturbations of a compatible structure `J₀` on `ξ` over `S`. There is a
separable Banach space `Λ` and a family `p ↦ J p` with `δ > 0` such that:
* `J p` is a smooth `dλ₀`-compatible complex structure on `ξ` for `‖p‖ < δ`;
* `J p → J₀` in every `C^k(S)` as `p → 0`;
* `(p, y) ↦ J p y` is `C^∞` on `Λ × V 1`;
* at every `p` with `‖p‖ < δ`, the derivatives `q ↦ ∂_q J p` are dense, uniformly on `S` and
  restricted to `ξ`, among the smooth fields `A` that are tangent to the compatible structures at
  `J p`: `A x` preserves `ξ_x`, anticommutes with `J p x` on `ξ_x`, and satisfies
  `ω₀(A v, J w) + ω₀(J v, A w) = 0` on `ξ_x`. -/
theorem exists_xiStructure_parameter_family (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) :
    ∃ (Λ : Type) (_ : NormedAddCommGroup Λ) (_ : NormedSpace ℝ Λ) (_ : CompleteSpace Λ)
      (_ : TopologicalSpace.SeparableSpace Λ) (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ), 0 < δ ∧
      (∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p)) ∧
      (∀ (k : ℕ) (η : ℝ), 0 < η → ∃ r > 0, ∀ p : Λ, ‖p‖ < r → IsXiClose H k η (J p) J₀) ∧
      ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2) ∧
      ∀ p : Λ, ‖p‖ < δ → ∀ A : V 1 → V 1 →L[ℝ] V 1, ContDiff ℝ ∞ A →
        (∀ x ∈ energySurface H, ∀ v w : V 1, IsInXi H x v → IsInXi H x w →
          IsInXi H x (A x v) ∧ A x (J p x v) = -(J p x (A x v)) ∧
            omega0 (A x v) (J p x w) + omega0 (J p x v) (A x w) = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ q : Λ, ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
          ‖fderiv ℝ (fun p' : Λ => J p' x) p q v - A x v‖ ≤ ε * ‖v‖ := by
  sorry

end FiniteEnergyPlane
