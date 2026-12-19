-- Prove2me | Theorems.hex_9e.hex_61.Thm_MixedEFM_PolyAlg_forced_assignment
-- name    : MixedEFM.PolyAlg.forced_assignment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:45.852719+00:00
-- url     : https://prove2.me/theorems/9e619a95-50b6-5e05-b73d-b6deba647a6f
-- title:
--   Max-weight matching with a pinned edge via a lexicographic assignment oracle
-- statement:
--   **Maximum-weight matching with one pinned edge, via a lexicographic assignment oracle.**
--
--   Let `solve` be an oracle for the lexicographic assignment problem. Given an $N\times N$ matrix whose entries are pairs $(w_{ij},c_{ij})$, with $w_{ij}\in\mathbb{Q}\cup\{\bot\}$ (where $\bot$ marks a forbidden cell) and $c_{ij}\in\mathbb{N}$, and assuming some permutation avoids all forbidden cells, the oracle returns a permutation $\sigma$ (row $i\mapsto\sigma(i)$) that:
--
--   1. avoids every forbidden cell; and
--   2. among all such permutations, lexicographically maximizes $\bigl(\sum_i w_{i\sigma(i)},\ \sum_i c_{i\sigma(i)}\bigr)$.
--
--   Let $k\le N$, let $w:\mathbb{N}\times\mathbb{N}\to\mathbb{Q}$ be a weight table (where $w(c,r)$ is the weight of assigning row $r$ to column $c$), and fix a row $q<k$ and a column $a<N$. Feed the oracle the $N\times N$ matrix whose rows $r<k$ carry the weights $w(\cdot,r)$, except that row $q$ is forbidden everywhere but column $a$, and whose rows $r\ge k$ are dummy rows of weight $0$. Then the oracle's first $k$ outputs define an injective map $F:[k]\to[N]$ with $F(q)=a$ which is optimal among all such maps:
--   $$
--   \sum_{r<k} w(G(r),r)\;\le\;\sum_{r<k} w(F(r),r)\qquad\text{for every injective } G:[k]\to[N] \text{ with } G(q)=a .
--   $$
--
--   In Algorithm 7 (Expansion) the $k$ rows are the meta-chores and the $N=n$ columns are the agents. The selection rule (3) maximizes $\mathrm{OPT}$-value plus the residual value of the agent receiving a fixed meta-chore. This lemma computes, for every pair (meta-chore $q$, agent $a$), the best matching that gives $q$ to $a$, using one oracle call.
--
--   **Formalization Note** The oracle specification is the correctness clause of `LexAssign.lex_assignment_polytime`. Forbidden cells are `none` and dummy rows are `(some 0, 0)`.
-- source:
--   Aziz, Lu, Mackenzie, Suzuki, 'Envy-free and efficient allocations for mixed goods, chores and cake', arXiv:2511.04891v2, Section 4.2, Algorithm 7 (Expansion) and Equation (3), pp. 25-26: computing V(w,v) = max over matchings F and meta-chores q of OPT-value + residual value.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Perm

namespace MixedEFM.PolyAlg

theorem forced_assignment
    (solve : List (List (Option ℚ × ℕ)) → List ℕ)
    (hS : ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
      (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
      ∃ σ : Equiv.Perm (Fin N),
        solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) = List.ofFn (fun i => (σ i : ℕ)) ∧
        (∀ i, (w i (σ i)).isSome) ∧ ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
          ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
          (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧ ∑ i, c i (τ i) ≤ ∑ i, c i (σ i)))
    (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ) (q : Fin k) (a : Fin N) :
    ∃ F : Fin k → Fin N, Function.Injective F ∧ F q = a ∧
      (∀ r : Fin k, (solve ((List.range N).map fun r => (List.range N).map fun c =>
          if r < k then (if r = (q : ℕ) ∧ c ≠ (a : ℕ) then ((none : Option ℚ), 0) else (some (w c r), 0))
          else (some 0, 0))).getD r 0 = F r) ∧
      ∀ G : Fin k → Fin N, Function.Injective G → G q = a →
        ∑ r : Fin k, w (G r) r ≤ ∑ r : Fin k, w (F r) r := by sorry

end MixedEFM.PolyAlg
