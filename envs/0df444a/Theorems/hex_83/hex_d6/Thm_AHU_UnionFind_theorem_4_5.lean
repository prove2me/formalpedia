-- Prove2me | Theorems.hex_83.hex_d6.Thm_AHU_UnionFind_theorem_4_5
-- name    : AHU.UnionFind.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:00.922853+00:00
-- url     : https://prove2.me/theorems/83d6166f-9331-5ade-961f-3b32dc26a7ea
-- title:
--   Theorem 4.5 — Algorithm 4.3 is not linear: some $n-1$ UNIONs and $n$ FINDs cost more than $cn$
-- statement:
--   For every tie-breaking of Algorithm 4.3 and every constant $c$ there are $n$ and a sequence $\sigma$ of exactly $n-1$ UNION and $n$ FIND instructions on $n$ elements that Algorithm 4.3 executes at a total cost of more than $c\,n$ time units. Hence the time complexity of Algorithm 4.3 is greater than $cn$ for every constant $c$.
--
--   Differences from the source:
--   - reading: Algorithm 4.3 has a time complexity which is greater than cn for any constant c → for every c there are n and a sequence of n − 1 UNION and n FIND instructions costing more than c·n; reason: the proof's sequences have n − 1 MERGE (UNION) and n FIND instructions (p. 139); without a bound on the length of σ the claim would be empty
--   - generalization: Algorithm 4.3 (one tie-breaking) → every tie-breaking function, the sequence chosen after it; reason: the printed algorithm is one tie-breaking
--   - encoding: time units → UNION costs 1, FIND(i) the number of vertices on its path to the root; reason: the cost model of p. 133
--   - encoding: UNION(i, j, k) replaces the two disjoint sets named i and j by their union named k; no two sets are ever given the same name (p. 124) → a run exists exactly when every UNION names two current sets with distinct roots and a name k used by no third set; reason: the book's standing assumption on the instruction sequence; FIND is always executable
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 4.5, p. 139

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43

namespace AHU.UnionFind

/-- **Theorem 4.5 (AHU 1974, p. 139).** Algorithm 4.3 has a time complexity which is greater than
`cn` for any constant `c`.

As in the proof: for every tie-breaking and every constant `c` there are `n` and a sequence of
`n − 1` UNION and `n` FIND instructions on `n` elements that Algorithm 4.3 executes at a cost of
more than `c n` time units. -/
theorem theorem_4_5 (tie : ℕ → Bool) (c : ℝ) :
    ∃ (n : ℕ) (σ : List (Instr n)), countUnions σ = n - 1 ∧ countFinds σ = n ∧
      ∃ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s ∧ c * n < cost := by sorry

end AHU.UnionFind
