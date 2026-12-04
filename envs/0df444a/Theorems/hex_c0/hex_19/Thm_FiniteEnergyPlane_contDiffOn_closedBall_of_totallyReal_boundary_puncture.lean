-- Prove2me | Theorems.hex_c0.hex_19.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary_puncture
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:30:37.394785+00:00
-- url     : https://prove2.me/theorems/c019ba7a-b5c0-5e0d-8560-a96865f78bce
-- title:
--   Removable boundary puncture for pseudoholomorphic disks with totally real boundary values
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $O\subset E$ open, and $J$ a smooth almost complex structure on $O$. Let $f:F\to E$ be smooth, injective with injective derivative on an open set $U\subset F$, and let $K\subset U$ be compact with
--   $$E=T_y\oplus J(f(y))\,T_y,\qquad T_y=Df(y)(F),\qquad\text{for all }y\in K .$$
--   Let $D$ be the closed unit disk and $\mathring D$ the open one. Let $v:D\to O$ be continuous on $D$, smooth on $D\setminus\{1\}$, $J$-holomorphic on $\mathring D$, with
--   $$v(z)\in f(K)\ \text{ for }|z|=1,\qquad \int_{\mathring D}|Dv|^2<\infty,$$
--   and assume there are $r>0$ and $C$ with $|z-1|\,|Dv(z)|\le C$ for all $z\in\mathring D$ with $|z-1|<r$. Then $v$ is smooth on all of $D$, including at the boundary point $1$.
--
--   Role: the boundary analogue of the removable singularity theorem for pseudoholomorphic curves, for a single puncture on the boundary of the disk with values in a totally real submanifold.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn ℝ ∞ v (closedBall 0 1)` (derivatives within the closed disk), and smoothness on $D\setminus\{1\}$ is the same predicate on `closedBall 0 1 \ {1}`. $J$-holomorphic means $\partial_s v+J(v)\partial_t v=0$ (`IsJHolomorphicOn`). $|Dv|$ is the operator norm of `fderiv ℝ v z`; the gradient bound is stated for interior points only.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Removable boundary puncture with totally real boundary values. Let `J` be a smooth almost complex
structure on an open set `O ⊆ E`, and let `f : F → E` be smooth and injective with injective derivative
on an open set `U ⊆ F`. Let `K ⊆ U` be compact, with `T = Df(y)(F)` and `J(f y) T` complementary for every
`y ∈ K`. Let `v` be continuous on the closed unit disk `D` with values in `O`, smooth on `D \ {1}`,
`J`-holomorphic on the open disk, with `v(z) ∈ f(K)` for `|z| = 1`, `∫_{|z|<1} |Dv|² < ∞`, and
`|z - 1| · |Dv(z)|` bounded for interior points `z` near `1`. Then `v` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_totallyReal_boundary_puncture {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (v : ℂ → E) (hvc : ContinuousOn v (closedBall 0 1))
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1 \ {1}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) v)
    (hmaps : Set.MapsTo v (closedBall 0 1) O) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ f '' K)
    (hE : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
