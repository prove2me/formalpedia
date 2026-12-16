-- Prove2me | Theorems.hex_99.hex_ff.Thm_WhitneyEmbedding_kernel_linear_maps_column_parametrization
-- name    : WhitneyEmbedding.kernel_linear_maps_column_parametrization
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:38:13.726488+00:00
-- url     : https://prove2.me/theorems/99ff99de-b9b5-5ec5-be6c-550e373ccfae
-- title:
--   Smooth linear parametrization of $\{L:\mathbb R^N\to\mathbb R^k : Lw=0\}$ near $w_m\neq0$ by $\mathbb R^{k(N-1)}$
-- statement:
--   Fix $N,k$ and an index $m\in\{1,\dots,N\}$. Write $\mathcal H=\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$.
--
--   There are a family of linear maps $\Psi_w:\mathbb R^{k(N-1)}\to\mathcal H$, indexed by $w\in\mathbb R^N$, and a single linear map $\Phi:\mathcal H\to\mathbb R^{k(N-1)}$, such that
--
--   1. $w\mapsto\Psi_w$ is $C^\infty$ on the open set $\{w: w_m\neq0\}$;
--   2. $\Phi\circ\Psi_w=\mathrm{id}$ for every $w$, so each $\Psi_w$ is injective with a left inverse that does not depend on $w$;
--   3. for every $w$ with $w_m\neq0$, the image of $\Psi_w$ is exactly the kernel of evaluation at $w$:
--   $$\{L\in\mathcal H:\ Lw=0\}=\Psi_w\bigl(\mathbb R^{k(N-1)}\bigr).$$
--
--   Concretely, $\mathbb R^{k(N-1)}$ stands for the maps vanishing on the basis vector $e_m$, i.e. "all columns except the $m$-th". The map $\Psi_w$ fills in the $m$-th column so that $Lw=0$:
--   $$\Psi_w(K)=K-\frac{1}{w_m}\,e_m^{*}\otimes K(w).$$
--
--   This is the local chart of the incidence set $\{(w,L): Lw=0\}$ used in dimension counts for generic linear projections. In the general-position step of the Whitney embedding theorem it parametrizes the linear maps killing a tangent vector, or a secant vector $G(x)-G(y)$, by $k(N-1)$ parameters.
--
--   **Formalization note.** The parameter space is `EuclideanSpace ℝ (Fin (k * (N - 1)))`, identified with the subspace of maps vanishing on $e_m$ by a linear isomorphism of equal dimension. In Lean $0^{-1}=0$, so $\Psi_w$ is defined for all $w$, but its image is only described when $w_m\neq0$.
-- source:
--   Standard local description of the incidence variety {(w,L) : Lw = 0} used in transversality and general-position arguments, e.g. V. Guillemin and A. Pollack, Differential Topology, Ch. 2 §3, and J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Ch. 6 (dimension counts for generic linear projections in the Whitney theorems): where the m-th coordinate of w is nonzero, the m-th column of L is determined by the others.

import Mathlib
open Function Filter Module Set Topology
open scoped ContDiff

theorem WhitneyEmbedding.kernel_linear_maps_column_parametrization (N k : ℕ) (m : Fin N) :
    ∃ (Ψ : EuclideanSpace ℝ (Fin N) →
          (EuclideanSpace ℝ (Fin (k * (N - 1))) →L[ℝ]
            (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k))))
      (Φ : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)) →L[ℝ]
            EuclideanSpace ℝ (Fin (k * (N - 1)))),
      ContDiffOn ℝ ∞ Ψ {w | w m ≠ 0} ∧
      (∀ w c, Φ (Ψ w c) = c) ∧
      ∀ w : EuclideanSpace ℝ (Fin N), w m ≠ 0 →
        ∀ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k),
          L w = 0 ↔ ∃ c, Ψ w c = L := by sorry
