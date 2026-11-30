-- Prove2me | Theorems.hex_66.hex_3f.Thm_ChenCapacityTerminals_Exact_Sched_pinned_pair_flow_optimal
-- name    : ChenCapacityTerminals.Exact.Sched.pinned_pair_flow_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:36.936434+00:00
-- url     : https://prove2.me/theorems/663fcaa7-1f81-5fc7-8f84-c809b615d5db
-- title:
--   Theorem 1.1, later batch: with pins outside an optimal $S$, one flow to $t\in S$ in the contraction has value $\lambda$
-- statement:
--   This is the correctness step of a later batch in the proof of Theorem 1.1: "In a later batch, every previously pinned vertex lies outside $S$. Its image remains feasible for $t$ with cost $\lambda$, and every admissible side in the contraction is an original rooted side. Hence the exact $q$-to-$t$ value is $\lambda<U$."
--
--   Let $G$ be a valid loopless directed network on $V$ with root $r$, and let $S$ be an optimal rooted sink side of value $\lambda=f(S)$. Let $A$ be a pinned set disjoint from $S$ and $t\in S$ a tested terminal. Let $R$ be the graph obtained by identifying $A\cup\{r\}$ to the root, i.e. the restriction to $C=V\setminus(A\cup\{r\})$. Then a single maximum flow from the root to $t$ in $R$ has value exactly $\lambda$. Its minimum-cut shore $X\subseteq C$ contains $t$, is a rooted side of the original graph with $f(X)=\lambda$, and is therefore a global rooted minimum cut of $G$.
--
--   **Formalization Note.** $R$ is the mission `Network` on `insert r C` with outside tails redirected to $r$. Rooted sides are `RootSide`, and flows on ordered pairs are bounded by `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1: 'In a later batch, every previously pinned vertex lies outside S. Its image remains feasible for t with cost lambda, and every admissible side in the contraction is an original rooted side. Hence the exact q-to-t value is lambda < U.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem pinned_pair_flow_optimal (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (r : ℕ)
    -- S is an optimal rooted sink side, of value λ = cut G S
    (S : Finset ℕ) (hS : RootSide G r S) (hSopt : ∀ Y, RootSide G r Y → cut G S ≤ cut G Y)
    -- every previously pinned vertex lies outside S, and t ∈ S is tested
    (A : Finset ℕ) (hAS : Disjoint A S) (t : ℕ) (htS : t ∈ S) :
    -- the contraction of A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- one r-to-t flow in the contraction, whose minimum shore X is a global rooted optimum
    ∃ (g : ℕ → ℕ → ℝ) (X : Finset ℕ),
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      (∀ v ∈ R.vertices, v ≠ r → v ≠ t →
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 0) ∧
      (R.vertices.sum fun u => g u t) - (R.vertices.sum fun w => g t w) = cut G S ∧
      X ⊆ C ∧ t ∈ X ∧ RootSide G r X ∧ cut G X = cut G S ∧
      ∀ Y, RootSide G r Y → cut G X ≤ cut G Y := by sorry

end ChenCapacityTerminals.Exact.Sched
