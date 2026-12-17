-- Prove2me | Theorems.hex_a0.hex_63.Thm_WhitneyEmbedding_dim_one_component_embedding
-- name    : WhitneyEmbedding.dim_one_component_embedding
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:01:37.946551+00:00
-- url     : https://prove2.me/theorems/a0639795-3d59-5c0e-9fbd-407f21ec3cba
-- title:
--   Every connected component of a smooth 1-manifold embeds smoothly into the unit ball of $\mathbb R^2$
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $1$-manifold without boundary and let $x\in M$. Then there are a clopen set $C\ni x$ and a smooth map $\varphi:M\to\mathbb R^2$ such that $\varphi(C)$ lies in the open unit ball, $\varphi|_C$ is a topological embedding, and $d\varphi_y$ is injective for all $y\in C$.
--
--   This is the connected-component form of the fact that every smooth $1$-manifold embeds smoothly in the plane. The natural choice of $C$ is the connected component of $x$.
--
--   **Formalization note.** The statement is phrased with a clopen set and a globally defined map, so that no open-submanifold structure is needed. A non-closed embedding is allowed.
-- source:
--   Classification of 1-manifolds: J. Milnor, Topology from the Differentiable Viewpoint, Appendix (Classifying 1-manifolds); D. Gale, The classification of 1-manifolds: a take-home exam, Amer. Math. Monthly 94 (1987), pp. 170-175.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_one_component_embedding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [SecondCountableTopology M] (x : M) :
    ∃ C : Set M, IsClopen C ∧ x ∈ C ∧ ∃ φ : M → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡 1) (𝓡 2) ∞ φ ∧ MapsTo φ C (Metric.ball 0 1) ∧
      IsEmbedding (C.restrict φ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 1) (𝓡 2) φ y) := by sorry
