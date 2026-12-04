-- Prove2me | Theorems.hex_c3.hex_f4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:20:50.21161+00:00
-- url     : https://prove2.me/theorems/c3f431d7-a6f6-5ea2-984b-bdf8d7c2cd87
-- title:
--   Uniform interior C^m bounds for pseudoholomorphic disks with bounded derivative in a compact set
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on its contact planes, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$. Let $K'\subset\mathbb{R}^{2n+2}\setminus\{0\}$ be compact, $z_0\in\mathbb{C}$, $r>0$ and $C\in\mathbb{R}$. Suppose that for all sufficiently large $k$ the map $v_k:\mathbb{C}\to\mathbb{R}^{2n+2}$ is smooth and $\tilde J$-holomorphic on the disk $B(z_0,r)$, maps it into $K'$, and satisfies $\|Dv_k(z)\|\le C$ for $z\in B(z_0,r)$. Then for every $m\ge0$ there is $M$ with
--   $$\|D^m v_k(z)\|\le M\qquad (z\in B(z_0,r/4))$$
--   for all sufficiently large $k$.
--
--   Role: uniform interior derivative bounds of every order for sequences of $\tilde J$-holomorphic disks with bounded first derivative, needed for $C^\infty_{\rm loc}$ compactness away from boundaries.
--
--   **Formalization Note** $D^m v$ is `iteratedFDeriv ℝ m v`, $\|Dv\|$ is the operator norm of `fderiv ℝ v`; "for all sufficiently large $k$" is `∀ᶠ k in atTop`, separately for each hypothesis.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform interior `C^m` bounds for `J̃`-holomorphic disks with bounded derivative and images in
a fixed compact set. Let `K' ⊆ ℝ²ⁿ⁺² \ {0}` be compact. Suppose that for all large `k` the map
`v k` is smooth and `J̃`-holomorphic on the disk `B(z₀, r)`, maps it into `K'`, and satisfies
`‖Dv k‖ ≤ C` there. Then for every `m` the `m`-th derivatives of `v k` are bounded on `B(z₀, r/4)`
uniformly in all large `k`. -/
theorem exists_bound_iteratedFDeriv_ball_of_norm_fderiv_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (z₀ : ℂ) (r : ℝ) (hr : 0 < r)
    (K' : Set (V n)) (hK'c : IsCompact K') (hK'0 : K' ⊆ {y | y ≠ 0}) (C : ℝ)
    (hv : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (v k) (ball z₀ r))
    (hhol : ∀ᶠ k in atTop, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball z₀ r) (v k))
    (hmaps : ∀ᶠ k in atTop, Set.MapsTo (v k) (ball z₀ r) K')
    (hder : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ r, ‖fderiv ℝ (v k) z‖ ≤ C) :
    ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 4),
      ‖iteratedFDeriv ℝ m (v k) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
