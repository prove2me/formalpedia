-- Prove2me | Theorems.hex_d0.hex_32.Thm_FiniteEnergyPlane_contDiffOn_family_of_isJHolomorphicOn_totallyReal
-- name    : FiniteEnergyPlane.contDiffOn_family_of_isJHolomorphicOn_totallyReal
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:39:07.78541+00:00
-- url     : https://prove2.me/theorems/d03228ed-9b66-5bb9-a2e9-52fd9eaf7711
-- title:
--   A family of holomorphic disks with totally real boundary depending smoothly on a parameter in $C^1$ is jointly smooth up to the boundary
-- statement:
--   Let $E$, $F$ be finite-dimensional real normed spaces, $G$, $Y$ real normed spaces, $D\subset\mathbb{C}$ the open unit disk and $\bar D$ the closed unit disk. Let $J$ be a smooth almost complex structure on an open set $O\subseteq E$. Let $f:F\to E$ be smooth, injective and with injective derivative on an open set $U\subseteq F$, and $K\subseteq U$ compact such that $Df(y)F$ and $J(f(y))Df(y)F$ are complementary subspaces of $E$ for every $y\in K$.
--
--   Let $B\subseteq G$ be open and $\Phi:\mathbb{C}\times G\to E$ smooth on $\bar D\times B$. Let $L_z:Y\to G$ and $L'_z:Y\to\mathcal{L}(\mathbb{C},G)$ be bounded linear maps with $\|L_z\|,\|L'_z\|\le C$ for $z\in\bar D$, such that for every $y\in Y$ the map $z\mapsto L_zy$ is $C^1$ on $\bar D$ with derivative within $\bar D$ equal to $L'_zy$. Let $I\subseteq\mathbb{R}$ be open and $\gamma:\mathbb{R}\to Y$ smooth on $I$. Assume that for every $\tau\in I$:
--   * $L_z\gamma(\tau)\in B$ and $u_\tau(z)=\Phi\big(z,L_z\gamma(\tau)\big)\in O$ for every $z\in\bar D$;
--   * $u_\tau$ is $J$-holomorphic on $D$;
--   * $u_\tau(z)\in f(K)$ for every $z$ with $|z|=1$.
--
--   Then $(\tau,z)\mapsto u_\tau(z)$ is of class $C^n$ on $I\times\bar D$ for every $n\in\mathbb{N}$.
--
--   Role: upgrades a family of holomorphic disks with totally real boundary that depends smoothly on a parameter only through a $C^1$-type representation to a jointly smooth family up to the boundary (used for the local family of disks in Hofer 1993, Theorem 17).
--
--   **Formalization Note** Almost complex structures are `JHolomorphic.IsAlmostComplexOn J O` (open $O$, $J$ smooth on $O$, $J^2=-1$); $J$-holomorphy on $D$ is `JHolomorphic.IsJHolomorphicOn J (ball 0 1)`; complementarity is `IsCompl` of `LinearMap.range (fderiv ℝ f y)` and its image under `J (f y)`; class $C^n$ on $I\times\bar D$ is `ContDiffOn ℝ n` on `I ×ˢ closedBall 0 1` of `fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- joint regularity of a smooth family of holomorphic disks with totally real boundary. Let `J`
be an almost complex structure on an open set `O ⊆ E`, and `f : F → E` smooth, injective and immersive on
an open `U ⊆ F`, with `K ⊆ U` compact and `Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let
`Φ` be smooth on `D × B` (`D` the closed unit disk, `B ⊆ G` open), `L z : Y → G` bounded linear maps,
uniformly bounded on `D`, such that for every `y` the map `z ↦ L z y` is `C¹` on `D` with derivative
within `D` equal to `L' z y`, `L' z` uniformly bounded on `D`. Let `γ` be smooth on an open `I ⊆ ℝ` and
suppose that for every `τ ∈ I` the map `u_τ = Φ(·, L(·)(γ τ))` is defined on `D` (values of `L z (γ τ)`
in `B`), takes values in `O`, is `J`-holomorphic on the open disk and maps the unit circle into `f(K)`.
Then `(τ, z) ↦ u_τ z` is `Cⁿ` on `I × D` for every `n`. -/
theorem contDiffOn_family_of_isJHolomorphicOn_totallyReal {E F G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (Φ : ℂ × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ B))
    (L : ℂ → Y →L[ℝ] G) (L' : ℂ → Y →L[ℝ] (ℂ →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ (fun z => L z y) (closedBall 0 1) z = L' z y)
    (hLC : ∀ z ∈ closedBall (0 : ℂ) 1, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ closedBall (0 : ℂ) 1, L z (γ τ) ∈ B ∧ Φ (z, L z (γ τ)) ∈ O)
    (hhol : ∀ τ ∈ I, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (fun z => Φ (z, L z (γ τ))))
    (hbd : ∀ τ ∈ I, ∀ z ∈ sphere (0 : ℂ) 1, Φ (z, L z (γ τ)) ∈ f '' K) (n : ℕ) :
    ContDiffOn ℝ n (fun p : ℝ × ℂ => Φ (p.2, L p.2 (γ p.1))) (I ×ˢ closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
