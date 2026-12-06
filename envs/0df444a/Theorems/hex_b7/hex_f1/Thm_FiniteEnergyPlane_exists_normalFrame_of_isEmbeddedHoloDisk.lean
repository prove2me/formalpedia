-- Prove2me | Theorems.hex_b7.hex_f1.Thm_FiniteEnergyPlane_exists_normalFrame_of_isEmbeddedHoloDisk
-- name    : FiniteEnergyPlane.exists_normalFrame_of_isEmbeddedHoloDisk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:37:32.976345+00:00
-- url     : https://prove2.me/theorems/b7f15a2c-d3b2-52ca-9b6b-a42464f6e239
-- title:
--   A complex normal frame along an embedded holomorphic disk, tangent to the spanning surface on the boundary
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J_0$ the induced almost complex structure on $\mathbb{R}\times S=\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $u_0$ be an embedded $\tilde J_0$-holomorphic disk, smooth on the closed unit disk $\bar D$, whose boundary loop is $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t)$ in the open unit disk $D$ and $t\mapsto c_0(t)-z_0$ of winding number $1$. Then there is a family $N(z):\mathbb{C}\to\mathbb{R}^4$ of real-linear maps, smooth in $z$ on $\bar D$, such that for all $z\in\bar D$:
--   * $N(z)$ is complex linear: $N(z)(i\nu)=\tilde J_0(u_0(z))\,N(z)\nu$;
--   * $N(z)$ is complementary to the tangent plane of $u_0$: $Du_0(z)a+N(z)b=0$ with $a,b\in\mathbb{C}$ only for $a=b=0$;
--
--   and on the boundary, $N(e^{2\pi it})1\in De(c_0(t))\,\mathbb{R}^2$ for all $t$.
--
--   Role: a trivialization of the complex normal bundle of $u_0$ adapted to the totally real boundary condition given by the surface $e$; an input for the linear theory at $u_0$ (`FiniteEnergyPlane.exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk`).
--
--   **Formalization Note** $\mathbb{R}^4$ is `V 1` and $\tilde J_0$ is `Jtilde H J₀`. The hypotheses on $e$, $z_0$, $u_0$, $c_0$ are `IsEmbeddedDisk`, `HasNicelyEllipticPoint`, `IsEmbeddedHoloDisk` and `HasDiskBoundary` (with $A$ the open unit disk) of `FiniteEnergyPlane_SpanningDisk`. $N$ is a map `ℂ → ℂ →L[ℝ] V 1`, smooth on $\bar D$ as `ContDiffOn ℝ ∞` on `closedBall 0 1`; $Du_0$ on $\bar D$ is `fderivWithin ℝ u₀ (closedBall 0 1)`, $e^{2\pi it}$ is `ccwLoop 1 t`, and the tangent plane of $e$ at $c_0(t)$ is `Set.range (fderiv ℝ e (c₀ t))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A complex normal frame along an embedded holomorphic disk with boundary on a disk in `S` near its
elliptic point, adapted to the boundary condition. In the setting of Hofer (1993), § 3, Theorem 17
(`e`, `z₀`, `u₀`, `c₀` as in `exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk`), there is a field
`N z : ℂ →L[ℝ] V 1` smooth on the closed unit disk such that
* `N z` is complex linear for `J̃₀(u₀ z)`;
* `N z` is complementary to the tangent plane of `u₀`: `Du₀(z) a + N z b = 0` only for `a = b = 0`;
* on the boundary, `N(e^{2πit}) 1` is tangent to the surface `e` at `c₀ t`. -/
theorem exists_normalFrame_of_isEmbeddedHoloDisk (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) :
    ∃ N : ℂ → ℂ →L[ℝ] V 1, ContDiffOn ℝ ∞ N (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ ν : ℂ,
        N z (Complex.I * ν) = Jtilde H J₀ (u₀ z) (N z ν)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ∀ t : ℝ, N (ccwLoop 1 t) 1 ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
