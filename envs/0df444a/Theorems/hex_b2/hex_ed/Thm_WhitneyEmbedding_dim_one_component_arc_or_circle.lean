-- Prove2me | Theorems.hex_b2.hex_ed.Thm_WhitneyEmbedding_dim_one_component_arc_or_circle
-- name    : WhitneyEmbedding.dim_one_component_arc_or_circle
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:32:21.616652+00:00
-- url     : https://prove2.me/theorems/b2ed1af7-5f03-51af-b764-c3046ceb5042
-- title:
--   Classification of $1$-manifolds: every connected component is an arc or a circle
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary. Call an open set $U\subseteq M$ an **arc** if there is a smooth function $\psi:M\to\mathbb R$ with $\psi(U)=(-1,1)$ such that $\psi|_U$ is a topological embedding with $d\psi_y\ne0$ for all $y\in U$ (that is, $U$ is smoothly diffeomorphic to an open interval), and a **circle** if there is a smooth map $\psi:M\to\mathbb R^2$ with $\psi(U)=S^1$ such that $\psi|_U$ is a topological embedding with injective differential on $U$.
--
--   Let $C\subseteq M$ be clopen and connected. Then $C$ is an arc or a circle.
--
--   This is the classification of connected smooth $1$-manifolds without boundary: each is diffeomorphic to $\mathbb R$ or to $S^1$.
--
--   **Formalization note.** Arcs and circles are described by maps defined on all of $M$, so no open-submanifold structure is needed.
-- source:
--   D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175; J. Milnor, Topology from the Differentiable Viewpoint, Appendix: Classifying 1-manifolds.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_component_arc_or_circle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) :
    (∃ ψ : M → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ψ ∧ ψ '' C = Ioo (-1) 1 ∧
      IsEmbedding ((C).restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) ψ y)) ∨
    (∃ ψ : M → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧
      ψ '' C = Metric.sphere 0 1 ∧ IsEmbedding ((C).restrict ψ) ∧
      ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) ψ y)) := by sorry
