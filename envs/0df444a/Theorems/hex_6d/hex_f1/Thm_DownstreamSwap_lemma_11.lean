-- Prove2me | Theorems.hex_6d.hex_f1.Thm_DownstreamSwap_lemma_11
-- name    : DownstreamSwap.lemma_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:28.739529+00:00
-- url     : https://prove2.me/theorems/6df19eed-c5e5-5307-9700-a0aa3f94d000
-- title:
--   Lemma 11 — a simple $d$-polytope with $k$ facets has a triangulation into at most $2\,d!\binom{k}{\lfloor d/2\rfloor}$ simplices on its vertices
-- statement:
--   Let $d\ge1$ and $P\subseteq\mathbb R^d$ a simple polytope (bounded, full-dimensional, every vertex on exactly $d$ facets) with $k$ facets. Then $P$ has a triangulation (a finite face-to-face family of $d$-simplices with disjoint interiors whose union is $P$) with at most $2\,d!\binom{k}{\lfloor d/2\rfloor}$ simplices, every vertex of which is a vertex of $P$.
--
--   Differences from the source:
--   - encoding: simple polytope P ⊆ R^d with k facets; triangulated → IsSimplePolytope P (bounded, full-dimensional, each vertex on exactly d facets), k = facetCount P, d ≥ 1; IsTriangulation (face-to-face d-simplices with disjoint interiors covering P); reason: the standard meanings, as used on pp. 22–23 (the pulling triangulation is face to face)
--   - reading: at most 2d!·binom(k, ⌊d/2⌋) = O(d! k^{⌊d/2⌋}) simplices → at most 2·d!·binom(k, d / 2) simplices (natural division); reason: the O(·) form is a consequence of the explicit bound and is not restated
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 11, p. 22

import Mathlib
import Definitions.hex_c1.hex_03.Def_DownstreamSwap_Polytopes

namespace DownstreamSwap

/-- **Lemma 11** (Triangulation Size) (Rivkin et al., Improved Multi-Dimensional Forecasting for
Swap Regret, arXiv:2606.29533v1, Lemma 11, p. 22). A simple polytope `P ⊆ ℝ^d` with `k` facets can
be triangulated using at most `2 d! binom(k, ⌊d/2⌋)` simplices and every vertex of these simplices
will also be a vertex of `P`.

**Formalization Note.**
* A simple polytope is bounded and full-dimensional with every vertex on exactly `d` facets
  (`IsSimplePolytope`, p. 23); `k` is its number of facets `facetCount P`; `d ≥ 1`.
* A triangulation is a finite face-to-face family of `d`-simplices with disjoint interiors whose
  union is `P` (`IsTriangulation`); the simplices are counted by their vertex sets.
* `⌊d/2⌋ = d / 2` (natural division). The `= O(d! k^{⌊d/2⌋})` remark is a consequence and is not
  restated.
-/
theorem lemma_11 (d : ℕ) (hd : 1 ≤ d) (P : Set (Fin d → ℝ)) (hP : IsSimplePolytope P) :
    ∃ 𝒯 : Finset (Finset (Fin d → ℝ)), IsTriangulation P 𝒯 ∧
      𝒯.card ≤ 2 * d.factorial * Nat.choose (facetCount P) (d / 2) ∧
      ∀ V ∈ 𝒯, (↑V : Set (Fin d → ℝ)) ⊆ Set.extremePoints ℝ P := by sorry

end DownstreamSwap
