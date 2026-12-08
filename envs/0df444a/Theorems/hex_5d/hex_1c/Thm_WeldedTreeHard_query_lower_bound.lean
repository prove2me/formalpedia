-- Prove2me | Theorems.hex_5d.hex_1c.Thm_WeldedTreeHard_query_lower_bound
-- name    : WeldedTreeHard.query_lower_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:37.468989+00:00
-- url     : https://prove2.me/theorems/5d1c820f-adf5-5cae-b4b9-6d57b685d5c7
-- title:
--   Query lower bound (Section 1) — constant-probability pathfinding in welded trees needs Ω(N^{1/24}) = Ω(2^{n/24}) queries
-- statement:
--   For every success probability $p\in(0,1]$ there is $c>0$ such that for every even $n$, every welded tree of height $n$ with a proper coloring and every quantum algorithm with $q\ge1$ queries (any finite workspace, any output map): if it outputs a path from entrance to exit with probability at least $p$, then $q\ge c\,2^{n/24}=c\,N^{1/24}$; for $\sigma\sim D_{sing}$ and for $\sigma\sim D_{prod}$.
--
--   Differences from the source:
--   - reading: "any quantum algorithm must make at least Ω(N^{1/24}) queries to produce a path with constant probability" → ∀ p ∈ (0, 1], ∃ c > 0, success probability ≥ p ⇒ q ≥ c·2^{n/24}; reason: a constant success probability p is fixed first and the Ω-constant may depend on it only
--   - generalization: the glued trees oracle with σ ∼ D_sing (p. 3, Section 4.4) → the bound under σ ∼ D_sing and under σ ∼ D_prod; reason: the proof establishes both (Theorem 3.10, Lemmas 4.5, 4.14, Theorem 4.29 for D_prod; Lemma 4.30 transfers to D_sing); the D_sing clause is the paper's statement
--   - generalization: a fixed welded tree G_n with a fixed proper coloring (Section 3.1, p. 12: "we will fix some edge coloring") → every valid welded-tree instance (published WeldedInstance.IsValid: bipartite weld cycle and proper 3-edge-coloring); reason: the fixed instance is one of them, so the statement specializes to the paper's
--   - generalization: "A outputs a path from entrance to exit" (labels pairwise distinct) → the published entrance–exit walk event (m ≥ 1, l_0 = 0, F(l_{i−1}, α_i) = l_i ≠ l_{i−1}, l_m the exit label); reason: every path is such a walk, so the bound for the larger event implies the bound for paths
--   - encoding: labels l ∈ [0, M] in the query registers and the answer l' ⊕ F(l, α) → (2n+1)-bit strings (published oracleFn/QReg); strings encoding a number > M are answered by the identity; reason: the XOR needs a bit-string encoding; on labels in [0, M] the oracle is unchanged
--   - encoding: the algorithm outputs x_path → an output map from the final measurement outcome to the list of steps (α_i, l_i); reason: every classical read-out of the measured outcome is such a map
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Query lower bound (Section 1, Ω(N^{1/24})), p. 3

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WeldedTreeHard

/-- **Query lower bound** (Miloschewsky–Podder, arXiv:2609.20651v1, Section 1, p. 3, and abstract):
any quantum algorithm must make at least `Ω(N^{1/24}) = Ω(2^{n/24})` queries to the oracle to produce a
path from entrance to exit with constant probability.

**Formalization Note.** For every success probability `p ∈ (0, 1]` there is a constant `c > 0` (depending
on `p` only) such that every algorithm with `q ≥ 1` queries (any finite workspace, any output map) that
succeeds with probability at least `p` on a welded tree of even height `n` (any valid instance)
makes `q ≥ c · 2^{n/24}` queries; for `σ ∼ D_sing` and for `σ ∼ D_prod`, with the success event of
`theorem_4_1`. -/
theorem query_lower_bound :
    ∀ p : ℝ, 0 < p → p ≤ 1 →
    ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, Even n →
      ∀ G : WeldedInstance n, G.IsValid →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ), 1 ≤ q →
      ∀ (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
        (out : ((Qubits (2 * n + 1) × Fin 3) × Qubits (2 * n + 1)) × W → List (Fin 3 × Qubits (2 * n + 1))),
        (p ≤ G.successProb (n / 2) A out → c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ q) ∧
        (p ≤ G.probOver (n / 2) (G.prodSupport (n / 2)) A
            (fun σ z => G.IsEntranceExitWalk (n / 2) σ (out z)) →
          c * (2 : ℝ) ^ ((n : ℝ) / 24) ≤ q) := by sorry

end WeldedTreeHard
