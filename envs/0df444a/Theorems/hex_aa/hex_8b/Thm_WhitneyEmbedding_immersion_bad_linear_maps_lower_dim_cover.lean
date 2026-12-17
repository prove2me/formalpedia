-- Prove2me | Theorems.hex_aa.hex_8b.Thm_WhitneyEmbedding_immersion_bad_linear_maps_lower_dim_cover
-- name    : WhitneyEmbedding.immersion_bad_linear_maps_lower_dim_cover
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:47:10.205583+00:00
-- url     : https://prove2.me/theorems/aa8bf23a-73f0-54fd-a668-43b0a24f51e0
-- title:
--   Dimension count: the linear maps spoiling an immersion lie in countably many $C^1$ images of lower-dimensional sets
-- statement:
--   Let $M$ be a Hausdorff, second-countable smooth real $n$-manifold without boundary, let $G:M\to\mathbb R^N$ be a smooth immersion, and let $k\ge 2n$. Write $\mathcal H=\operatorname{Hom}(\mathbb R^N,\mathbb R^k)$, a space of dimension $Nk$, and call $L\in\mathcal H$ **bad** if $L\circ G$ fails to be an immersion at some point, i.e. $L\circ dG_x$ is not injective for some $x\in M$.
--
--   Then the bad set is covered by countably many $C^1$ images of compact subsets of $\mathbb R^{Nk-1}$. Precisely, there are convex sets $U_i\subseteq\mathbb R^{Nk-1}$, compact sets $K_i\subseteq U_i$ and maps $f_i:\mathbb R^{Nk-1}\to\mathcal H$ of class $C^1$ on $U_i$ ($i\in\mathbb N$) such that
--   $$\{L\in\mathcal H:\ L\circ G \text{ is not an immersion}\}\ \subseteq\ \bigcup_{i\in\mathbb N} f_i(K_i).$$
--
--   This is the dimension count behind the general-position step of the Whitney immersion theorem. A bad $L$ kills a nonzero tangent vector $dG_x(u)$. Such pairs (point $x$, tangent direction $[u]$, and a linear map vanishing on $dG_x(u)$) form a family of dimension
--   $$n+(n-1)+k(N-1)=Nk-(k-2n+1)\le Nk-1 .$$
--   Second countability of $M$ supplies countably many local parametrizations of this family.
--
--   **Formalization note.** The parameter space is $\mathbb R^{Nk-1}$ (natural-number subtraction). Lower-dimensional parameter families can be padded by unused coordinates. When $Nk=0$ the bad set is empty, so the statement holds trivially.
-- source:
--   Dimension count in the general-position proof of the Whitney immersion theorem: H. Whitney, Differentiable manifolds, Ann. of Math. 37 (1936), pp. 645-680; J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., GTM 218, Ch. 6 (proof of the Whitney immersion theorem by generic projections); V. Guillemin and A. Pollack, Differential Topology, Ch. 1 §8 (Whitney immersion via the tangent bundle and Sard's theorem).

import Mathlib
open Function Filter Module Set Topology
open scoped Manifold ContDiff

theorem WhitneyEmbedding.immersion_bad_linear_maps_lower_dim_cover (n : ℕ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M]
    (N : ℕ) (G : M → EuclideanSpace ℝ (Fin N))
    (hG : ContMDiff (𝓡 n) (𝓡 N) ∞ G)
    (hGd : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) G x))
    (k : ℕ) (hk : 2 * n ≤ k) :
    ∃ (f : ℕ → EuclideanSpace ℝ (Fin (N * k - 1)) →
          (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k)))
      (U K : ℕ → Set (EuclideanSpace ℝ (Fin (N * k - 1)))),
      (∀ i, Convex ℝ (U i)) ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, ContDiffOn ℝ 1 (f i) (U i)) ∧
      ∀ L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k),
        (∃ x, ¬ Injective (mfderiv (𝓡 n) (𝓡 k) (L ∘ G) x)) → ∃ i, L ∈ f i '' K i := by sorry
