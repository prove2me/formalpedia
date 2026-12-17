-- Prove2me | Theorems.hex_77.hex_9b.Thm_WhitneyEmbedding_embedding_of_clopen_local_embeddings
-- name    : WhitneyEmbedding.embedding_of_clopen_local_embeddings
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:01:48.284115+00:00
-- url     : https://prove2.me/theorems/779b36d5-48df-55f9-b944-4295c5ec27e4
-- title:
--   Gluing embeddings of clopen pieces: if every point lies in a clopen set that embeds into the unit ball of $\mathbb R^m$, then $M$ embeds into $\mathbb R^m$
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary and let $m\ge1$. Suppose every $x\in M$ lies in a clopen set $C\subseteq M$ for which there is a smooth map $\varphi:M\to\mathbb R^m$ such that
--   - $\varphi(C)$ lies in the open unit ball,
--   - $\varphi|_C:C\to\mathbb R^m$ is a topological embedding, and
--   - $d\varphi_y$ is injective for every $y\in C$.
--
--   Then there is a smooth map $f:M\to\mathbb R^m$ that is a topological embedding and has injective differential everywhere.
--
--   This is the assembly step that reduces embedding problems to connected manifolds: a manifold with countably many components embeds once each component embeds in a bounded region.
--
--   **Formalization note.** Using maps defined on all of $M$ (rather than on the pieces as submanifolds) avoids open-submanifold structures. Only a topological embedding is required, not a closed one.
-- source:
--   Standard assembly argument for manifolds with countably many components; see e.g. J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 1 (components of a manifold are open and countable) and Ch. 4 (smooth embeddings).

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.embedding_of_clopen_local_embeddings (n m : ℕ) (hm : 1 ≤ m)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (h : ∀ x : M, ∃ C : Set M, IsClopen C ∧ x ∈ C ∧ ∃ φ : M → EuclideanSpace ℝ (Fin m),
      ContMDiff (𝓡 n) (𝓡 m) ∞ φ ∧ MapsTo φ C (Metric.ball 0 1) ∧
      IsEmbedding (C.restrict φ) ∧ ∀ y ∈ C, Injective (mfderiv (𝓡 n) (𝓡 m) φ y)) :
    ∃ f : M → EuclideanSpace ℝ (Fin m),
      ContMDiff (𝓡 n) (𝓡 m) ∞ f ∧ IsEmbedding f ∧
      ∀ x, Injective (mfderiv (𝓡 n) (𝓡 m) f x) := by sorry
