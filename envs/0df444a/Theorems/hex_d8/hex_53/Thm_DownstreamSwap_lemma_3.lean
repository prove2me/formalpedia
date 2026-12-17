-- Prove2me | Theorems.hex_d8.hex_53.Thm_DownstreamSwap_lemma_3
-- name    : DownstreamSwap.lemma_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:30.235906+00:00
-- url     : https://prove2.me/theorems/d853a23f-a29c-5be9-beee-1e41e20f69db
-- title:
--   Lemma 3 — the best-response regions on a finite set split into $c_d k^{\lceil d/2\rceil}$ simplices with no point on a boundary
-- statement:
--   For every $d\ge1$ there is $c_d>0$ such that for every convex compact $C\subseteq[0,1]^d$, finite $P\subseteq C$, $k\ge1$ and utility $u:[k]\times C\to[0,1]$ affine in its second argument, there is a finite collection $\mathcal S$ of $d$-simplices in $\mathbb R^d$ with pairwise disjoint interiors such that (1) $|\mathcal S|\le c_dk^{\lceil d/2\rceil}$; (2) no point of $P$ lies on the boundary of a simplex of $\mathcal S$; (3) every point of $P$ lies in the interior of exactly one simplex of $\mathcal S$; (4) for every $\sigma\in\mathcal S$, all points of $P\cap\sigma$ have the same best response $\mathrm{BR}(u,\cdot)$.
--
--   Differences from the source:
--   - reading: a collection S of simplices in R^d with disjoint interiors → a finite family of nondegenerate d-simplices (vertex sets of d + 1 affinely independent points), pairwise disjoint interiors; reason: clause 3 needs simplices with nonempty interior, and the proof (p. 24) projects full-dimensional facet simplices
--   - encoding: P ∩ σ contains points from at most one best response region of u → any two points of P in σ have the same best response BR(u, ·); reason: best response regions are the level sets of BR(u, ·) on C (Definition 3)
--   - encoding: |S| ≤ c_d k^{⌈d/2⌉} for some constant depending only on d → ∃ c_d > 0 chosen after d ≥ 1 and before C, P, k, u; ⌈d/2⌉ = (d + 1) / 2 in ℕ; reason: the constant depends only on d
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 3, p. 10

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_c1.hex_03.Def_DownstreamSwap_Polytopes

namespace DownstreamSwap

/-- **Lemma 3** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 3, p. 10; restated p. 23). Consider a convex, compact space
`C ⊆ [0,1]^d` and a finite collection of points `P ⊆ C`. Fix a utility function
`u : [k] × C → [0,1]`, affine in its second argument. There exists a collection `S` of simplices in
`ℝ^d` with disjoint interiors such that
1. `|S| ≤ c_d k^{⌈d/2⌉}` for some constant depending only on the dimension `d`;
2. no point of `P` lies on the boundary of a simplex `σ ∈ S`;
3. every point in `P` lies in the interior of exactly one simplex `σ ∈ S`;
4. for every simplex `σ ∈ S`, the set `P ∩ σ` contains points from at most one best response
   region of `u`.

**Formalization Note.**
* `c_d > 0` is chosen after `d ≥ 1` and before `C`, `P`, `k`, `u`.
* The simplices are nondegenerate `d`-simplices given by their vertex sets (`IsFullSimplex`),
  `σ = convexHull V`; "disjoint interiors" is pairwise for distinct members; boundary is
  `frontier`.
* (4) "points from at most one best response region" is: any two points of `P ∩ σ` have the same
  best response `BR(u, ·)` (smallest-index tie-break).
* `⌈d/2⌉ = (d + 1) / 2` (natural division); actions `Fin k`, `k ≥ 1`.
-/
theorem lemma_3 :
    ∀ d : ℕ, 1 ≤ d → ∃ cd : ℝ, 0 < cd ∧
      ∀ C : Set (Fin d → ℝ), Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∀ P : Finset (Fin d → ℝ), (↑P : Set (Fin d → ℝ)) ⊆ C →
      ∀ (k : ℕ) [NeZero k] (u : Fin k → (Fin d → ℝ) → ℝ), IsUtility C u →
      ∃ S : Finset (Finset (Fin d → ℝ)),
        (∀ V ∈ S, IsFullSimplex V) ∧
        (∀ V ∈ S, ∀ W ∈ S, V ≠ W →
          Disjoint (interior (convexHull ℝ (↑V : Set (Fin d → ℝ))))
            (interior (convexHull ℝ (↑W : Set (Fin d → ℝ))))) ∧
        (S.card : ℝ) ≤ cd * (k : ℝ) ^ ((d + 1) / 2) ∧
        (∀ p ∈ P, ∀ V ∈ S, p ∉ frontier (convexHull ℝ (↑V : Set (Fin d → ℝ)))) ∧
        (∀ p ∈ P, ∃! V, V ∈ S ∧ p ∈ interior (convexHull ℝ (↑V : Set (Fin d → ℝ)))) ∧
        (∀ V ∈ S, ∀ p ∈ P, ∀ q ∈ P, p ∈ convexHull ℝ (↑V : Set (Fin d → ℝ)) →
          q ∈ convexHull ℝ (↑V : Set (Fin d → ℝ)) → br u p = br u q) := by sorry

end DownstreamSwap
