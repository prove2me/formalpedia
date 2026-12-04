-- Prove2me | Theorems.hex_65.hex_76.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_continuousOn_boundary_puncture
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_of_continuousOn_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:41:44.273012+00:00
-- url     : https://prove2.me/theorems/65762369-cd38-5b7b-97ae-850330e9270d
-- title:
--   A finite-energy pseudoholomorphic disk continuous at a boundary puncture is smooth there
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $v:D\to\mathbb{R}^4$ be continuous on $D$, smooth on $D\setminus\{1\}$ with $v\ne0$ there, $\tilde J$-holomorphic on $\mathring D$, with
--   $$E(v)<\infty,\qquad v(z)\in e(K)\ \text{ for all }|z|=1 .$$
--   For interior points we write $|\nabla v(z)|=|D(a\circ v)(z)|+|D(\operatorname{pr}\circ v)(z)|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$. Assume there are $r>0$ and $C$ with $|z-1|\,|\nabla v(z)|\le C$ for all $z\in\mathring D$ with $|z-1|<r$. Then $v$ is smooth on $D$, including at the boundary point $1$.
--
--   Role: the regularity step of Hofer's Theorem 32 on boundary punctures, once continuity at the puncture is known.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn ℝ ∞ v (closedBall 0 1)` (derivatives within the closed disk); $|\nabla v|$ is `gradNorm H v`; $E(v)$ is Hofer's energy on the open disk.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Smoothness at a continuous boundary puncture. Let `v` be continuous on the closed unit disk, smooth on it
away from the boundary point `1`, nonvanishing there, `J̃`-holomorphic with finite Hofer energy on the open
disk, with `v(z) ∈ e(K)` for every `|z| = 1`, and with `|z - 1| · |∇v(z)|` bounded for interior points `z`
near `1`. Then `v` is smooth on the whole closed unit disk. -/
theorem contDiffOn_closedBall_of_continuousOn_boundary_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℂ → V 1) (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ {1}))
    (hv₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v)
    (hE : energy H (ball 0 1) v < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H v z ≤ C) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
