-- Prove2me | Theorems.hex_53.hex_81.Thm_FiniteEnergyPlane_tendsto_norm_sub_one_mul_fderiv_boundary_puncture
-- name    : FiniteEnergyPlane.tendsto_norm_sub_one_mul_fderiv_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T15:08:12.241851+00:00
-- url     : https://prove2.me/theorems/5381d1c4-883b-58f9-b228-a35834b34b72
-- title:
--   Decay of the weighted gradient at a boundary puncture of a finite-energy pseudoholomorphic disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $u:D\setminus\{1\}\to\mathbb{R}^4\setminus\{0\}$ be smooth, $\tilde J$-holomorphic on $\mathring D$, with
--   $$E(u)<\infty,\qquad u(z)\in e(K)\ \text{ for }|z|=1,\ z\ne1 .$$
--   For interior points we write $|\nabla u(z)|=|D(a\circ u)(z)|+|D(\operatorname{pr}\circ u)(z)|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$. Assume there are $r>0$ and $C$ with $|z-1|\,|\nabla u(z)|\le C$ for all $z\in\mathring D$ with $|z-1|<r$. Then
--   $$|z-1|\,\|Du(z)\|\to0\qquad(z\to1,\ z\in\mathring D).$$
--
--   Role: the bounded weighted gradient at a boundary puncture in fact decays; a step towards continuity at the puncture in Hofer's Theorem 32.
--
--   **Formalization Note** The limit is `Tendsto (fun z => ‖z - 1‖ * ‖fderiv ℝ u z‖) (𝓝[ball 0 1] 1) (𝓝 0)`. $\|Du(z)\|$ is the operator norm of the derivative of $u$ as a map into $\mathbb{R}^4$ (`‖fderiv ℝ u z‖`); $|\nabla u|$ is `gradNorm H u`; $E(u)$ is Hofer's energy on the open disk.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Decay of the weighted gradient at a boundary puncture. Under the hypotheses of Hofer (1993),
Theorem 32, together with the bound `|z - 1| · |∇u(z)| ≤ C` for interior points `z` near `1`, the
quantity `|z - 1| · ‖Du(z)‖` tends to `0` as `z → 1` inside the open unit disk. -/
theorem tendsto_norm_sub_one_mul_fderiv_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    Tendsto (fun z => ‖z - 1‖ * ‖fderiv ℝ u z‖) (𝓝[ball 0 1] 1) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
