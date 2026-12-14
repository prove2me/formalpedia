-- Prove2me | Theorems.hex_71.hex_f0.Thm_AHU_UnionFind_theorem_4_4
-- name    : AHU.UnionFind.theorem_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:05.219022+00:00
-- url     : https://prove2.me/theorems/71f0f4b7-b522-53ef-9e8f-269d12695a12
-- title:
--   Theorem 4.4 (corrected: n ≠ 1) — Algorithm 4.3 executes cn UNION and FIND instructions within $c'\,n\,G(n)$ time units
-- statement:
--   For every constant $c$ there is a constant $c'$, depending only on $c$, such that for every $n\ne1$, every sequence $\sigma$ of at most $cn$ UNION and FIND instructions on $n$ elements, and every tie-breaking, Algorithm 4.3 (union by size with path compression) executes $\sigma$ in at most
--   $$c'\,n\,G(n)$$
--   time units, where a UNION costs one unit, a FIND$(i)$ costs the number of vertices on the path from $i$ to its root, and $G(n)$ is the least $k$ with $F(k)\ge n$ ($F(0)=1$, $F(i)=2^{F(i-1)}$).
--
--   Differences from the source:
--   - correction: every n → every n ≠ 1; reason: at n = 1, G(1) = 0 so c′·n·G(n) = 0, while σ = FIND(1) has length 1 ≤ c·1 for c ≥ 1 and costs 1 time unit; the book's proof bounds the rank groups only 'For n > 1' (p. 134); n = 0 is kept (no instructions on zero elements, so σ is empty and the bound holds)
--   - generalization: a sequence of cn instructions → any sequence of length at most c·n, c real; reason: a sequence of exactly cn instructions has length ≤ c·n
--   - encoding: time units (UNION one unit; FIND proportional to the number of vertices on the path, p. 133) → UNION costs 1, FIND(i) costs the number of vertices on the path from i to its root, both ends included; reason: constant factors are absorbed in c′ (footnote, p. 133)
--   - generalization: Algorithm 4.3's tie rule (the 'wlg' of Fig. 4.19, i.e. the root of set i becomes the son at a tie) → every tie-breaking function tie : ℕ → Bool, the m-th UNION using tie m at a tie; reason: the printed rule is tie ≡ true; ties are 'broken arbitrarily' (p. 130), so every rule is covered
--   - encoding: UNION(i, j, k) replaces the two disjoint sets named i and j by their union named k; no two sets are ever given the same name (p. 124) → a run exists exactly when every UNION names two current sets with distinct roots and a name k used by no third set; reason: the book's standing assumption on the instruction sequence; FIND is always executable
--   - encoding: elements and set names 1, …, n → Fin n (i ↦ i − 1); vertex v_i of the forest is element i; reason: 0-based indices; ELEMENT[i] = v_i is the identity because there are no INSERTs
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 4.4, p. 135

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_74.hex_f4.Def_AHU_UnionFind_TowerFG

namespace AHU.UnionFind

/-- **Theorem 4.4 (AHU 1974, p. 135; corrected: `n ≠ 1`).** Let `c` be any constant. Then there
exists another constant `c'` depending on `c` such that Algorithm 4.3 will execute a sequence `σ`
of `cn` UNION and FIND instructions on `n` elements in at most `c' n G(n)` time units.

`c'` depends only on `c`; the bound holds for every `n ≠ 1`, every sequence of at most `c n`
instructions that Algorithm 4.3 can execute, and every tie-breaking. (At `n = 1`, `G(1) = 0` and a
single `FIND(1)` costs 1, so the printed statement fails there; at `n = 0` there are no
instructions and the bound holds.) -/
theorem theorem_4_4 (c : ℝ) :
    ∃ c' : ℝ, ∀ n : ℕ, n ≠ 1 → ∀ (σ : List (Instr n)), (σ.length : ℝ) ≤ c * n →
      ∀ (tie : ℕ → Bool) (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s →
        (cost : ℝ) ≤ c' * n * G n := by sorry

end AHU.UnionFind
