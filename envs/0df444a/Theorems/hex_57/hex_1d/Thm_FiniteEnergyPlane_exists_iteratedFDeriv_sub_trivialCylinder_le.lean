-- Prove2me | Theorems.hex_57.hex_1d.Thm_FiniteEnergyPlane_exists_iteratedFDeriv_sub_trivialCylinder_le
-- name    : FiniteEnergyPlane.exists_iteratedFDeriv_sub_trivialCylinder_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:19.860573+00:00
-- url     : https://prove2.me/theorems/571d1f34-5121-5a81-88c3-58344838024b
-- title:
--   Pseudoholomorphic maps close to a trivial cylinder are close to it with all derivatives
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped, $p\mapsto J_p$ a smooth family of compatible complex structures on $\xi$ ($\|p\|<\delta$, parameters in a normed space), $\|p_0\|<\delta$, and $P=(x,T)$ a periodic Reeb orbit. Write $(a,w)$ for the coordinates of $\mathbb R^4\setminus\{0\}\cong\mathbb R\times S$.
--
--   For every $k\in\mathbb N$ and $\theta>0$ there is $b>0$ such that the following holds for all $p$ with $\|p\|<\delta$, $\|p-p_0\|<b$ and all $d,c\in\mathbb R$. If $U$ is a smooth $\tilde J_p$-holomorphic map on the open unit disk avoiding $0$ with
--   $$\big|(a,w)(U(s+it))-(-Ts+d,\;x(-Tt+c))\big|\le b\quad\text{for } |s+it|<1,$$
--   then the $k$-th derivative at $(0,0)$ of the difference $(s,t)\mapsto (a,w)(U(s+it))-(-Ts+d,x(-Tt+c))$ has norm at most $\theta$.
--
--   **Role.** Quantitative smooth closeness to a trivial cylinder, uniform in the map, in the shifts $d,c$ and in nearby almost complex structures. It applies to unit windows of cylindrical ends.
--
--   **Formalization note.** $(a,w)$ is `symplCoord H`; derivatives are taken on `ℝ × ℝ`, with $(s,t)$ read as the complex number `⟨s, t⟩`. No energy or derivative bound is assumed.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- `C⁰` closeness to a trivial cylinder gives `C^k` closeness at the centre. Let `S = H⁻¹(1)` be strictly
star-shaped, `p ↦ J p` a smooth family of compatible structures on `ξ` for `‖p‖ < δ`, `‖p₀‖ < δ`, and `P = (x, T)` a
periodic Reeb orbit. For every `k` and `θ > 0` there is `b > 0` such that for `‖p - p₀‖ < b`, every smooth
`J̃_{J p}`-holomorphic `U` on the unit disk avoiding `0`, whose symplectization coordinates are `b`-close to
`s + it ↦ (-Ts + d, x(-Tt + c))` for some `d, c`, has `k`-th derivative at `0` within `θ` of that of this map.
The number `b` does not depend on `U`, `d`, `c` or `p`. -/
theorem exists_iteratedFDeriv_sub_trivialCylinder_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (P : ReebOrbit H) (k : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < b → ∀ (U : ℂ → V 1) (d c : ℝ),
      ContDiffOn ℝ ∞ U (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, U z ≠ 0) →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) (ball 0 1) U →
      (∀ z ∈ ball (0 : ℂ) 1,
        dist (symplCoord H (U z)) (-P.T * z.re + d, P.x (-P.T * z.im + c)) ≤ b) →
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => symplCoord H (U ⟨q.1, q.2⟩) -
        (-P.T * q.1 + d, P.x (-P.T * q.2 + c))) 0‖ ≤ θ := by
  sorry

end FiniteEnergyPlane
