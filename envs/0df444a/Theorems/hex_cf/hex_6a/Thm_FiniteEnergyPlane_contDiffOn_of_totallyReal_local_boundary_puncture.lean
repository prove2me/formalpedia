-- Prove2me | Theorems.hex_cf.hex_6a.Thm_FiniteEnergyPlane_contDiffOn_of_totallyReal_local_boundary_puncture
-- name    : FiniteEnergyPlane.contDiffOn_of_totallyReal_local_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T15:20:49.413292+00:00
-- url     : https://prove2.me/theorems/cf6a2004-2330-5e52-983b-600ff70fd6f8
-- title:
--   Smoothness at a boundary puncture with totally real boundary values, from hypotheses near the puncture only
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $O\subset E$ and $J$ a smooth almost complex structure on $O$. Let $U\subset F$ be open and $f:F\to E$ smooth on $U$, injective on $U$, with injective derivative on $U$; let $K\subset U$ be compact such that for every $y\in K$ the tangent space $T_y=Df(y)F$ and $J(f(y))T_y$ are complementary in $E$. Let $D$ be the closed unit disk, $\mathring D$ the open one, and $r>0$.
--
--   Let $v:\mathbb{C}\to E$ be continuous on $D\cap B_r(1)$ with values in $O$, smooth on $(D\cap B_r(1))\setminus\{1\}$, $J$-holomorphic on $\mathring D\cap B_r(1)$, with $v(z)\in f(K)$ for $z\in\partial D\cap B_r(1)$, $\int_{\mathring D\cap B_r(1)}\|Dv\|^2<\infty$, and $|z-1|\,\|Dv(z)\|\le C$ for $z\in\mathring D$ with $|z-1|<s_0$ (some $s_0>0$, $C$).
--
--   Then there is $s>0$ such that $v$ is smooth on $D\cap B_s(1)$ (smoothness at boundary points taken within $D$).
--
--   Role: the local form of `FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary_puncture`, with no hypothesis away from the boundary point $1$.
--
--   **Formalization Note** Same conventions as `FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary_puncture`, with every hypothesis restricted to `ball 1 r`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32 (local form)

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Removable boundary puncture with totally real boundary values, local form. Let `J` be a smooth almost
complex structure on an open set `O ⊆ E`, and let `f : F → E` be smooth and injective with injective derivative
on an open set `U ⊆ F`. Let `K ⊆ U` be compact, with `T = Df(y)(F)` and `J(f y) T` complementary for every
`y ∈ K`. Let `r > 0` and let `v` be continuous on `D ∩ B_r(1)` (`D` the closed unit disk) with values in `O`,
smooth on `(D ∩ B_r(1)) \ {1}`, `J`-holomorphic on the open disk within distance `r` of `1`, with
`v(z) ∈ f(K)` for `|z| = 1, |z - 1| < r`, finite `∫ |Dv|²` on the open disk within distance `r` of `1`, and
`|z - 1| · ‖Dv(z)‖` bounded for interior `z` near `1`. Then `v` is smooth on `D ∩ B_s(1)` for some `s > 0`. -/
theorem contDiffOn_of_totallyReal_local_boundary_puncture {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (r : ℝ) (hr : 0 < r) (v : ℂ → E) (hvc : ContinuousOn v (closedBall 0 1 ∩ ball 1 r))
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1 ∩ ball 1 r) v)
    (hmaps : Set.MapsTo v (closedBall 0 1 ∩ ball 1 r) O)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, v z ∈ f '' K)
    (hE : ∫⁻ z in ball (0 : ℂ) 1 ∩ ball 1 r, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) < ⊤)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * ‖fderiv ℝ v z‖ ≤ C) :
    ∃ s : ℝ, 0 < s ∧ ContDiffOn ℝ ∞ v (closedBall 0 1 ∩ ball 1 s) := by
  sorry

end FiniteEnergyPlane
