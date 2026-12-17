-- Prove2me | Theorems.hex_94.hex_23.Thm_WhitneyEmbedding_dim_one_compact_component_circle
-- name    : WhitneyEmbedding.dim_one_compact_component_circle
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:37:30.389617+00:00
-- url     : https://prove2.me/theorems/942338f5-e1ea-5b89-a75d-3b14d7cd429d
-- title:
--   A compact connected component of a smooth $1$-manifold is a smoothly embedded circle
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary, and let $C\subseteq M$ be a clopen, connected and compact subset (for instance a compact connected component of $M$). Then there is a smooth map $\psi:M\to\mathbb R^2$ such that
--   $$\psi(C)\subseteq S^1=\{v\in\mathbb R^2:\ \|v\|=1\},$$
--   $\psi|_C:C\to\mathbb R^2$ is a topological embedding, and $d\psi_y$ is injective for every $y\in C$.
--
--   This is the compact half of the classification of $1$-manifolds: every compact connected smooth $1$-manifold without boundary is diffeomorphic to the circle.
--
--   **Formalization note.** Since $C$ is clopen, it is described through a map defined on all of $M$; no open-submanifold structure is needed.
-- source:
--   J. Milnor, Topology from the Differentiable Viewpoint, Univ. Press of Virginia 1965, Appendix: Classifying 1-manifolds; D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_compact_component_circle
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M]
    (C : Set M) (hC : IsClopen C) (hCc : IsConnected C) (hCk : IsCompact C) :
    ∃ ψ : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 1) (𝓡 2) ∞ ψ ∧ MapsTo ψ C (Metric.sphere 0 1) ∧
      IsEmbedding (C.restrict ψ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) ψ y) := by sorry
