-- Prove2me | Theorems.hex_49.hex_da.Thm_AHU_UnionFind_lemma_4_4
-- name    : AHU.UnionFind.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:00.927552+00:00
-- url     : https://prove2.me/theorems/49da6c84-f4df-5622-8af4-0158756e5e6d
-- title:
--   Lemma 4.4 — UNIONs build a tree $T'(k)$ containing $T(k)$ in which a quarter of the vertices are leaves of $T(k)$
-- statement:
--   For every $k\ge0$ there are $n$ and a sequence $\sigma$ of UNION instructions on $n$ elements such that, for every tie-breaking, Algorithm 4.3 executes $\sigma$, and in the resulting forest some tree $T'(k)$ (root $r$) contains $T(k)$ as a subgraph — an injective map $e$ from the vertices of $T(k)$ into the tree of $r$ with $\mathrm{FATHER}[e(x)]=e(y)$ whenever $y$ is the father of $x$ in $T(k)$ — and
--   $$|T'(k)|\le4\cdot|\{e(x): x\text{ a leaf of }T(k)\}|,$$
--   i.e. at least one quarter of the vertices of $T'(k)$ are leaves of $T(k)$.
--
--   Differences from the source:
--   - generalization: with a sequence of UNION instructions we can create T′(k) (Algorithm 4.3 with its tie-breaking) → one sequence σ that works for every tie-breaking; reason: the book's algorithm is one tie-breaking; ∃σ ∀tie implies ∃σ for it
--   - encoding: T′(k) contains as a subgraph the tree T(k) → an injective map of T(k)'s vertices into the tree of r preserving every father link; reason: a subgraph of a rooted tree is an edge-preserving injection
--   - encoding: at least one-quarter of the vertices in T′(k) are leaves of T(k) → |tree of r| ≤ 4 · #(images of leaves of T(k)); reason: same inequality without division
--   - encoding: UNION(i, j, k) replaces the two disjoint sets named i and j by their union named k; no two sets are ever given the same name (p. 124) → a run exists exactly when every UNION names two current sets with distinct roots and a name k used by no third set; reason: the book's standing assumption on the instruction sequence; FIND is always executable
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 4.4, p. 137

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_5f.hex_fb.Def_AHU_UnionFind_TreeT

namespace AHU.UnionFind

open Classical in
/-- **Lemma 4.4 (AHU 1974, p. 137).** With a sequence of UNION instructions we can create, for any
`k ≥ 0`, a tree `T'(k)` that contains as a subgraph the tree `T(k)`. Furthermore, at least
one-quarter of the vertices in `T'(k)` are leaves of `T(k)`.

There are `n` and a sequence `σ` of UNION instructions on `n` elements such that, for every
tie-breaking, Algorithm 4.3 executes `σ`, and in the resulting forest some tree (root `r`, the tree
`T'(k)`) contains an injective, father-preserving copy `e` of `T(k)` and has at most four times as
many vertices as there are images of leaves of `T(k)`. -/
theorem lemma_4_4 (k : ℕ) :
    ∃ (n : ℕ) (σ : List (Instr n)), (∀ ins ∈ σ, ins.isUnion = true) ∧
      ∀ tie : ℕ → Bool, (∃ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s) ∧
        ∀ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s →
          ∃ (r : Fin n) (e : TVertex k → Fin n), s.father r = none ∧ Function.Injective e ∧
            (∀ x y : TVertex k, tFather x = some y → s.father (e x) = some (e y)) ∧
            (∀ x : TVertex k, IsDesc s.father (e x) r) ∧
            (treeVerts s.father r).card ≤
              4 * (Finset.univ.filter (fun v : Fin n => ∃ x : TVertex k, IsTLeaf x ∧ e x = v)).card := by sorry

end AHU.UnionFind
