-- Prove2me | Theorems.hex_54.hex_9f.Thm_FiniteEnergyPlane_exists_deriv_sequence_of_clm_family
-- name    : FiniteEnergyPlane.exists_deriv_sequence_of_clm_family
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:28:59.034992+00:00
-- url     : https://prove2.me/theorems/549fd4c2-178b-5e71-bb0a-414ba8fd0e1b
-- title:
--   Parameter derivatives of all orders for a family depending smoothly on a pointwise linear representation
-- statement:
--   Let $V,E,G,Y$ be real normed spaces, $S\subseteq V$ a set of unique differentiability, $B\subseteq G$ open and $\Phi:V\times G\to E$ smooth on $S\times B$. Let $L_z:Y\to G$ and $L'_z:Y\to\mathcal{L}(V,G)$ be bounded linear maps with $\|L_z\|,\|L'_z\|\le C$ for $z\in S$, such that for every $y\in Y$ the map $z\mapsto L_zy$ is $C^1$ on $S$ with derivative within $S$ equal to $L'_zy$. Let $I\subseteq\mathbb{R}$ be open and $\gamma:\mathbb{R}\to Y$ smooth on $I$, with $L_z\gamma(\tau)\in B$ for $\tau\in I$, $z\in S$.
--
--   Then there are maps $w_k:\mathbb{R}\times V\to E$, $k\in\mathbb{N}$, with $w_0(\tau,z)=\Phi(z,L_z\gamma(\tau))$ such that for every $k$:
--
--   * $w_k$ is continuous on $I\times S$;
--   * $w_k(\tau,\cdot)$ is $C^1$ on $S$ for every $\tau\in I$, and $(\tau,z)\mapsto D_zw_k(\tau,z)$ is continuous on $I\times S$;
--   * $\partial_\tau w_k=w_{k+1}$ on $I\times S$.
--
--   Role: a family built from a smooth curve in a function space (through evaluation maps $L_z$) and a smooth chart $\Phi$ is smooth in the parameter, with every parameter derivative $C^1$ in the space variable.
--
--   **Formalization Note** $D_z$ is `fderivWithin ℝ · S` and $\partial_\tau$ is `HasDerivAt`. `UniqueDiffOn ℝ S` holds for instance for convex sets with nonempty interior.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `S ⊆ V` be a set of unique differentiability, `B ⊆ G` open, `Φ` smooth on `S × B`, and
`L z : Y → G` bounded linear maps, uniformly bounded for `z ∈ S`, such that `z ↦ L z y` is `C¹` on `S`
for every `y` with derivative within `S` equal to `L' z y`, where `L' z` is uniformly bounded. Let `γ` be
smooth on an open `I ⊆ ℝ` with `L z (γ τ) ∈ B`. Then `w 0 (τ, z) = Φ (z, L z (γ τ))` has parameter
derivatives `w k` of every order on `I × S`; each `w k` is continuous on `I × S`, with `C¹` slices whose
derivative within `S` is continuous on `I × S`. -/
theorem exists_deriv_sequence_of_clm_family {V E G Y : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Set V) (hS : UniqueDiffOn ℝ S) (Φ : V × G → E) (B : Set G) (hB : IsOpen B)
    (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ B))
    (L : V → Y →L[ℝ] G) (L' : V → Y →L[ℝ] (V →L[ℝ] G)) (C : ℝ)
    (hL : ∀ y : Y, ContDiffOn ℝ 1 (fun z => L z y) S ∧
      ∀ z ∈ S, fderivWithin ℝ (fun z => L z y) S z = L' z y)
    (hLC : ∀ z ∈ S, ‖L z‖ ≤ C ∧ ‖L' z‖ ≤ C)
    (I : Set ℝ) (hI : IsOpen I) (γ : ℝ → Y) (hγ : ContDiffOn ℝ ∞ γ I)
    (hγB : ∀ τ ∈ I, ∀ z ∈ S, L z (γ τ) ∈ B) :
    ∃ w : ℕ → ℝ × V → E, (∀ p, w 0 p = Φ (p.2, L p.2 (γ p.1))) ∧ ∀ k,
      ContinuousOn (w k) (I ×ˢ S) ∧ (∀ τ ∈ I, ContDiffOn ℝ 1 (fun z => w k (τ, z)) S) ∧
      ContinuousOn (fun p : ℝ × V => fderivWithin ℝ (fun z => w k (p.1, z)) S p.2) (I ×ˢ S) ∧
      ∀ p ∈ I ×ˢ S, HasDerivAt (fun τ => w k (τ, p.2)) (w (k + 1) p) p.1 := by
  sorry

end FiniteEnergyPlane
