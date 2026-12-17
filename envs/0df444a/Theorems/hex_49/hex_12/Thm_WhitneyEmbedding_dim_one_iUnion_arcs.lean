-- Prove2me | Theorems.hex_49.hex_12.Thm_WhitneyEmbedding_dim_one_iUnion_arcs
-- name    : WhitneyEmbedding.dim_one_iUnion_arcs
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:32:32.298208+00:00
-- url     : https://prove2.me/theorems/4912f828-d02a-53f5-8485-ebc7172cf3e8
-- title:
--   An increasing union of arcs in a $1$-manifold is an arc
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary. Call an open set $U\subseteq M$ an **arc** if there is a smooth function $\psi:M\to\mathbb R$ with $\psi(U)=(-1,1)$ such that $\psi|_U$ is a topological embedding with $d\psi_y\ne0$ for all $y\in U$ (that is, $U$ is smoothly diffeomorphic to an open interval).
--
--   Let $U_0\subseteq U_1\subseteq\cdots$ be open arcs in $M$. Then
--   $$\bigcup_{k}U_k\ \text{is an arc.}$$
--
--   This is the limiting step in the classification of noncompact connected $1$-manifolds: an increasing union of open intervals is again diffeomorphic to an open interval.
--
--   **Formalization note.** Arcs and circles are described by maps defined on all of $M$, so no open-submanifold structure is needed.
-- source:
--   D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175; J. Milnor, Topology from the Differentiable Viewpoint, Appendix: Classifying 1-manifolds.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_iUnion_arcs
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (U : ℕ → Set M) (hmono : Monotone U) (hU : ∀ k, IsOpen (U k))
    (ha : ∀ k, (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' (U k) = Ioo (-1) 1 ∧
      IsEmbedding ((U k).restrict ψ) ∧ ∀ y ∈ (U k), Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y))) :
    (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' (⋃ k, U k) = Ioo (-1) 1 ∧
      IsEmbedding ((⋃ k, U k).restrict ψ) ∧ ∀ y ∈ (⋃ k, U k), Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)) := by sorry
