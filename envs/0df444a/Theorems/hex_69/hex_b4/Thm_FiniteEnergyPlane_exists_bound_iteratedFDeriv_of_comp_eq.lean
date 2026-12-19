-- Prove2me | Theorems.hex_69.hex_b4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_comp_eq
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_of_comp_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:54:06.80133+00:00
-- url     : https://prove2.me/theorems/69b4796c-8440-52b8-b005-7b99a93efedc
-- title:
--   Uniform derivative bounds for the outer factor of a composition with a local diffeomorphism
-- statement:
--   Let $E,F,G$ be finite-dimensional real normed spaces, $n\in\mathbb N$ and $K\in\mathbb R$. There is a constant $M$, depending only on these data, with the following property. Let $P:E\to F$, $B:E\to G$, $V:F\to G$ and $x\in E$ be such that $P$ and $B$ are $C^n$ at $x$, $V$ is $C^n$ at $P(x)$, and $V(P(y))=B(y)$ for $y$ near $x$. Suppose that $DP(x)$ is bijective with $\|v\|\le K\|DP(x)v\|$ for all $v\in E$, and
--   $$\|D^kP(x)\|\le K,\qquad\|D^kB(x)\|\le K\qquad(1\le k\le n).$$
--   Then $\|D^kV(P(x))\|\le M$ for $1\le k\le n$.
--
--   Role: a uniform chain-rule estimate, for maps written in changing coordinates with bounded geometry. With $G=E$ and $B=\mathrm{id}$ it bounds the derivatives of a local inverse of $P$.
--
--   **Formalization Note** $D^k$ is `iteratedFDeriv ℝ k`. $M$ is chosen before $P$, $B$, $V$ and $x$.
-- source:
--   Standard (Faà di Bruno formula and inverse function theorem)

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Uniform derivative bounds for the outer factor of a composition. Let `E`, `F`, `G` be finite-dimensional
real normed spaces, `n : ℕ` and `K : ℝ`. There is `M` such that whenever `V ∘ P = B` near `x`, the maps are `Cⁿ`
at `x`, `x` and `P x`, `DP(x)` is bijective with `‖v‖ ≤ K ‖DP(x) v‖`, and the derivatives of `P` and `B` at `x` of
orders `1, …, n` are bounded by `K`, the derivatives of `V` at `P x` of orders `1, …, n` are bounded by `M`. -/
theorem exists_bound_iteratedFDeriv_of_comp_eq {E F G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (P : E → F) (B : E → G) (V : F → G) (x : E), ContDiffAt ℝ n P x →
      ContDiffAt ℝ n B x → ContDiffAt ℝ n V (P x) → (∀ᶠ y in 𝓝 x, V (P y) = B y) →
      Function.Bijective (fderiv ℝ P x) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ P x v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k P x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k B x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V (P x)‖ ≤ M := by
  sorry

end FiniteEnergyPlane
