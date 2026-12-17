-- Prove2me | Theorems.hex_85.hex_ec.Thm_WhitneyEmbedding_dim_two_component_embedding
-- name    : WhitneyEmbedding.dim_two_component_embedding
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:01:39.285865+00:00
-- url     : https://prove2.me/theorems/85ecd9ae-34d5-5192-ab5f-f97cdb89892a
-- title:
--   Every connected component of a smooth 2-manifold embeds smoothly into the unit ball of $\mathbb R^4$
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth $2$-manifold without boundary and let $x\in M$. Then there are a clopen set $C\ni x$ and a smooth map $\varphi:M\to\mathbb R^4$ such that $\varphi(C)$ lies in the open unit ball, $\varphi|_C$ is a topological embedding, and $d\varphi_y$ is injective for all $y\in C$.
--
--   This is the connected-component form of the classical fact that every smooth surface, compact or not, orientable or not, embeds smoothly in $\mathbb R^4$. The natural choice of $C$ is the connected component of $x$.
--
--   **Formalization note.** The statement is phrased with a clopen set and a globally defined map, so that no open-submanifold structure is needed. A non-closed embedding is allowed.
-- source:
--   H. Whitney, The self-intersections of a smooth n-manifold in 2n-space, Ann. of Math. 45 (1944), pp. 220-246 (the cases n<=2 are treated separately); I. Richards, On the classification of noncompact surfaces, Trans. AMS 106 (1963), pp. 259-269; M. W. Hirsch, Differential Topology, GTM 33.

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.dim_two_component_embedding
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] (x : M) :
    ∃ C : Set M, IsClopen C ∧ x ∈ C ∧ ∃ φ : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 2) (𝓡 4) ∞ φ ∧ MapsTo φ C (Metric.ball 0 1) ∧
      IsEmbedding (C.restrict φ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 2) (𝓡 4) φ y) := by sorry
