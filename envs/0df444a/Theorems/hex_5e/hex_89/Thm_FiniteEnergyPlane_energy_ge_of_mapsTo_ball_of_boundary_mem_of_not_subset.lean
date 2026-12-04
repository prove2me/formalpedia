-- Prove2me | Theorems.hex_5e.hex_89.Thm_FiniteEnergyPlane_energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset
-- name    : FiniteEnergyPlane.energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:18:12.702886+00:00
-- url     : https://prove2.me/theorems/5e89d400-5fd8-5ac9-ac6a-7e1f784b63d5
-- title:
--   Monotonicity lemma for pseudoholomorphic disks with boundary on the surface e(K)
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   There are $r_0>0$ and $c>0$, depending only on $H$, $J$, $e$ and $K$, with the following property. Let $x\in e(K)$, $0<r\le r_0$, and let $U\subseteq\mathbb{C}$ be open with $D\not\subseteq U$. Let $u:\mathbb{C}\to\mathbb{R}^4$ be smooth on $U\cap D$ and $\tilde J$-holomorphic on $U\cap\mathring D$, with
--   $$u(U\cap\partial D)\subset e(K),\qquad u(U\cap D)\subset B_r(x),$$
--   such that $(U\cap D)\cap u^{-1}(L)$ is compact for every compact $L\subset B_r(x)$, and with $x\in u(U\cap D)$. Then
--   $$\int_{U\cap\mathring D}\|Du(z)\|^2\,ds\,dt\ \ge\ c\,r^2 .$$
--
--   Role: the monotonicity lemma at the boundary: a pseudoholomorphic piece with boundary on $e(K)$ that passes through a point $x\in e(K)$ and leaves every compact part of $B_r(x)$ carries energy of order $r^2$. It is the boundary counterpart of `FiniteEnergyPlane.energy_ge_of_mapsTo_ball`.
--
--   **Formalization Note** $U\cap D$ is `U ∩ closedBall 0 1` and $U\cap\partial D$ is `U ∩ sphere 0 1`; the condition $D\not\subseteq U$ is `¬ closedBall (0 : ℂ) 1 ⊆ U`; smoothness is `ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1)`; the energy is the lower Lebesgue integral `∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)` with the operator norm of the derivative of $u$ as a map into $\mathbb{R}^4$; the norm on $\mathbb{R}^4$ and the balls are those of `V 1`.
-- source:
--   Standard (boundary monotonicity for pseudoholomorphic curves with totally real boundary); cf. R. Ye, Gromov's compactness theorem for pseudo holomorphic curves, Trans. AMS 342 (1994); used in H. Hofer, Invent. Math. 114 (1993), proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Monotonicity at the boundary surface `e(K)`. There are `r₀ > 0` and `c > 0`, depending only on
`H`, `J`, `e` and `K`, with the following property. Let `x ∈ e(K)`, `0 < r ≤ r₀`, and let `U ⊆ ℂ` be
open, not containing the whole closed unit disk. Let `u` be smooth on `U ∩ D` (`D` the closed unit disk), `J̃`-holomorphic on `U ∩ D°`, with
`u(U ∩ ∂D) ⊆ e(K)`, mapping `U ∩ D` properly into the ball `B_r(x)`, and with `x` in its image.
Then the Dirichlet energy `∫_{U ∩ D°} ‖Du‖²` is at least `c r²`. -/
theorem energy_ge_of_mapsTo_ball_of_boundary_mem_of_not_subset (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ e '' K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U : Set ℂ, IsOpen U → ¬ closedBall (0 : ℂ) 1 ⊆ U → ∀ u : ℂ → V 1, ContDiffOn ℝ ∞ u (U ∩ closedBall 0 1) →
        JHolomorphic.IsJHolomorphicOn (Jtilde H J) (U ∩ ball 0 1) u →
        (∀ z ∈ U ∩ sphere (0 : ℂ) 1, u z ∈ e '' K) →
        Set.MapsTo u (U ∩ closedBall 0 1) (ball x r) →
        (∀ L : Set (V 1), IsCompact L → L ⊆ ball x r →
          IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' L)) →
        x ∈ u '' (U ∩ closedBall 0 1) →
        ENNReal.ofReal (c * r ^ 2) ≤ ∫⁻ z in U ∩ ball 0 1, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  sorry

end FiniteEnergyPlane
