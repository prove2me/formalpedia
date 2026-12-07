-- Prove2me | Theorems.hex_78.hex_1d.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:35:54.74886+00:00
-- url     : https://prove2.me/theorems/781deba5-26a9-5bc1-a702-15d1fcade2b7
-- title:
--   Pseudoholomorphic disks of class C¹ with totally real boundary values are smooth up to the boundary
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $O\subseteq E$ open and $J$ a smooth almost complex structure on $O$. Let $f:F\to E$ be smooth and injective with injective derivative on an open set $U\subseteq F$, and let $K\subseteq U$ be compact with
--   $$E=T_y\oplus J(f(y))\,T_y,\qquad T_y=Df(y)(F),$$
--   for every $y\in K$ (the submanifold $f(K)$ is totally real). Let $v:\bar D\to O$ be of class $C^1$ on the closed unit disk $\bar D$, $J$-holomorphic on the open disk $D$, i.e. $\partial_sv+J(v)\partial_tv=0$, and with $v(z)\in f(K)$ for $|z|=1$.
--
--   Then $v$ is smooth on $\bar D$, up to the boundary.
--
--   Role: the boundary regularity of pseudoholomorphic disks with totally real boundary conditions, without punctures; companion of `FiniteEnergyPlane.contDiffOn_closedBall_of_totallyReal_boundary_puncture`.
--
--   **Formalization Note** $C^1$ and smooth on $\bar D$ are `ContDiffOn ℝ 1` and `ContDiffOn ℝ ∞` on `closedBall 0 1` (derivatives within the closed disk); $J$-holomorphic on $D$ is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)` and the almost complex structure is `JHolomorphic.IsAlmostComplexOn J O`. The splitting is `IsCompl` of the range of `fderiv ℝ f y` and its image under `J (f y)`.
-- source:
--   D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS Colloquium Publications 52 (2012), Theorem B.4.1 and § B.4; H. Hofer, Invent. Math. 114 (1993), § 3

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary regularity for pseudoholomorphic disks with totally real boundary values. Let `J` be a
smooth almost complex structure on an open set `O ⊆ E`, and let `f : F → E` be smooth and injective
with injective derivative on an open set `U ⊆ F`. Let `K ⊆ U` be compact, with `T = Df(y)(F)` and
`J(f y) T` complementary for every `y ∈ K`. Let `v` be `C¹` on the closed unit disk `D` (derivatives
within `D`) with values in `O`, `J`-holomorphic on the open disk, with `v(z) ∈ f(K)` for `|z| = 1`.
Then `v` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_totallyReal_boundary {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (v : ℂ → E) (hv : ContDiffOn ℝ 1 v (closedBall 0 1))
    (hhol : JHolomorphic.IsJHolomorphicOn J (ball 0 1) v)
    (hmaps : Set.MapsTo v (closedBall 0 1) O) (hb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ f '' K) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
