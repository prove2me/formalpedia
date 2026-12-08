-- Prove2me | Theorems.hex_aa.hex_b1.Thm_Nemytskii_iteratedFDeriv_bounds_of_contDiffOn_prod_univ
-- name    : Nemytskii.iteratedFDeriv_bounds_of_contDiffOn_prod_univ
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:58:22.627112+00:00
-- url     : https://prove2.me/theorems/aab1f42c-5f02-5f3c-859c-168c368aea80
-- title:
--   Uniform bounds for partial derivatives of a map smooth on a compact set times the whole space
-- statement:
--   Let $X$ be a topological space, $P$, $E$, $F$ real normed spaces with $E$ proper, $K\subseteq P$ compact with unique differentiability (every point of $K$ has a tangent cone spanning $P$, e.g. a convex set with nonempty interior), and $\Psi:P\times E\to F$ a map that is $C^\infty$ on $K\times E$. Let $p:X\to P$ be continuous with values in $K$.
--
--   Then for every $x\in X$ the partial map $a\mapsto\Psi(p(x),a)$ is $C^\infty$ on $E$; for every $k$ its $k$-th derivative $(x,a)\mapsto D^k_a\Psi(p(x),a)$ is jointly continuous on $X\times E$; and for every $k$ and $R$ this derivative is bounded on $X\times\overline B(0,R)$.
--
--   Role: these are exactly the hypotheses under which the superposition operator $u\mapsto(x\mapsto\Psi(p(x),u(x)))$ is smooth on bounded continuous functions (`Nemytskii.exists_contDiff_superposition`). Unlike the version for globally smooth $\Psi$, here $\Psi$ need only be smooth on $K\times E$, e.g. with $K$ a closed disk.
--
--   **Formalization Note** "$C^\infty$ on $K\times E$" is `ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)`; unique differentiability is `UniqueDiffOn ℝ K`; $E$ and $F$ live in one universe; the derivatives are `iteratedFDeriv ℝ k`.
-- source:
--   Standard; cf. A. Ambrosetti, G. Prodi, A Primer of Nonlinear Analysis, Cambridge 1993, Ch. 1 (superposition operators)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

open Metric Set Filter Topology
open scoped ContDiff

namespace Nemytskii

universe u

/-- If `Ψ : P × E → F` is `C^∞` on `K ×ˢ univ`, where `K ⊆ P` is compact with unique
differentiability and `E` is proper, and `p : X → P` is continuous with values in `K`, then the
partial maps `a ↦ Ψ (p x, a)` are `C^∞`, and each of their derivatives is jointly continuous in
`(x, a)` and bounded on `X × closedBall 0 R` for every `R`. -/
theorem iteratedFDeriv_bounds_of_contDiffOn_prod_univ {X : Type*} [TopologicalSpace X]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : P × E → F) (K : Set P) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) (p : X → P) (hp : Continuous p) (hpK : ∀ x, p x ∈ K) :
    (∀ x, ContDiff ℝ ∞ ((fun x a => Ψ (p x, a)) x)) ∧
      (∀ k : ℕ, Continuous (fun y : X × E => iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) y.1) y.2)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) x) a‖ ≤ C := by
  sorry

end Nemytskii
