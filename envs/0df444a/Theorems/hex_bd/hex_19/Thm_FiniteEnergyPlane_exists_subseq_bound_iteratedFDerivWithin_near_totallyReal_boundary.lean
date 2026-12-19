-- Prove2me | Theorems.hex_bd.hex_19.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary
-- name    : FiniteEnergyPlane.exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:29:04.559461+00:00
-- url     : https://prove2.me/theorems/bd19e097-88ba-5b1e-b8b6-98f1cba14cb2
-- title:
--   Uniform derivative bounds near a totally real boundary point for converging almost complex structures
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $O\subset E$ open, and $J_\nu\to J$ smooth almost complex structures on $O$, converging in $C^\infty_{loc}$. Let $U\subset F$ be open, $f:U\to E$ a smooth injective immersion and $K\subset U$ compact with $f(K)\subset O$, such that for $y\in K$
--   $$E=Df(y)F\oplus J(f(y))\,Df(y)F.$$
--   Let $D$ be the closed unit disk, $|z_0|=1$ and $\delta>0$. Let $u_\nu:D\cap B_\delta(z_0)\to E$ be smooth, $J_\nu$-holomorphic with $\|Du_\nu\|\le C$ at the points of the open disk, and with $u_\nu(z)\in f(K)$ for $|z|=1$.
--
--   Then there are a subsequence $(u_{\nu_i})$ and $r>0$ such that for every $m$ there is $M$ with $\|D^mu_{\nu_i}(z)\|\le M$ for all $i$ and all $z\in D$ with $|z-z_0|<r$.
--
--   Role: boundary regularity estimate for families of $J$-holomorphic disks with varying $J$. Used for `FiniteEnergyPlane.exists_bound_iteratedFDeriv_jtilde_family_near_sphere`.
--
--   **Formalization Note** $D^m$ is the derivative within the closed unit disk, `iteratedFDerivWithin ℝ m _ (closedBall 0 1)`. $E$ and $F$ live in `Type`. $f$ is defined on all of $F$ and the hypotheses concern $U$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Uniform bounds near a boundary point for varying almost complex structures. Let `J_ν → J` in `C^∞_loc` be almost complex
structures on an open set `O ⊆ E`, `f : F → E` smooth, injective and immersive on an open `U ⊆ F`, `K ⊆ U` compact with `f(K) ⊆ O` and
`Df(y)(F)`, `J(f y) Df(y)(F)` complementary for `y ∈ K`. Let `D` be the closed unit disk, `|z₀| = 1`, `δ > 0`, and let `u ν` be smooth on
`D ∩ B_δ(z₀)`, `J_ν`-holomorphic with `‖Du ν‖ ≤ C` in its interior, mapping the points of the unit circle in `B_δ(z₀)` into `f(K)`. Then for a
subsequence there is `r > 0` such that, for every `m`, the `m`-th derivatives within `D` are bounded on `{z ∈ D, |z - z₀| < r}`, uniformly. -/
theorem exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (hKO : f '' K ⊆ O)
    (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ) (hδ : 0 < δ) (u : ℕ → ℂ → E)
    (hu : ∀ ν, ContDiffOn ℝ ∞ (u ν) (closedBall 0 1 ∩ ball z₀ δ))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) (ball 0 1 ∩ ball z₀ δ) (u ν))
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z₀ δ, u ν z ∈ f '' K)
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1 ∩ ball z₀ δ, ‖fderiv ℝ (u ν) z‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ r > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖z - z₀‖ < r → ‖iteratedFDerivWithin ℝ m (u (φ ν)) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
