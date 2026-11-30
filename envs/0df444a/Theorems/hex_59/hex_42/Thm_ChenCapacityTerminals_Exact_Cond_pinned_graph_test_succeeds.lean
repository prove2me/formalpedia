-- Prove2me | Theorems.hex_59.hex_42.Thm_ChenCapacityTerminals_Exact_Cond_pinned_graph_test_succeeds
-- name    : ChenCapacityTerminals.Exact.Cond.pinned_graph_test_succeeds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:57:46.861028+00:00
-- url     : https://prove2.me/theorems/5942a9f5-77de-4e66-bebd-b0087673a436
-- title:
--   Corollary 4.1: the pinned graph is conditioned and its one-oracle-call test saturates
-- statement:
--   This is Corollary 4.1 of the source together with step 2 of its schedule, with the conditioning test made by one lawful exact oracle call. Corollary 4.1 states: "If $L\le\lambda$, identifying $P_d\cup\{r\}$ and any further vertices to a common root yields a graph conditioned for the surviving original masses at rate $\eta_d$ ... Every remaining sink side has exactly its original capacity." Step 2 of the schedule reads: "identify $A\cup\{r\}$ to $q$ in the original graph. Test condition (3) at rate $\eta_d$."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, let $b$ be integer masses, and let $\eta\ge0$. Let $P\subseteq A$ be the probes and pinned vertices, and assume inequality (2) at rate $\eta$ for every nonroot set avoiding the probes:
--   $$
--   \eta\,b(X)\le f(X)\qquad\text{for all } X\subseteq V\setminus\{r\} \text{ with } X\cap P=\emptyset .
--   $$
--   Let $C=V\setminus(A\cup\{r\})$, and let $R$ be $G$ with $A\cup\{r\}$ identified to the root: vertex set $C\cup\{r\}$, the arcs with head in $C$, and other tails redirected to $r$. Then:
--   1. every remaining sink side keeps its original capacity: $f_R(X)=f_G(X)$ for all $X\subseteq C$;
--   2. $R$ is conditioned at rate $\eta$ for the original masses;
--   3. with a fresh supersink $z\notin V$, the single oracle call on the test network of $R$ (arcs $v\to z$ of capacity $\eta\,b(v)$ for $v\in C$) saturates every added arc:
--   $$
--   f_T(X_z)=\eta\,b(C),
--   $$
--   where $X_z$ is the returned shore.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned`, and $b(Y)$ is `mass b Y`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Corollary 4.1 ('identifying P_d ∪ {r} and any further vertices to a common root yields a graph conditioned ... Every remaining sink side has exactly its original capacity') and schedule step 2 ('identify A ∪ {r} to q ... Test condition (3) at rate eta_d').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cond

theorem pinned_graph_test_succeeds (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (P A : Finset ℕ) (hPA : P ⊆ A) (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η)
    -- inequality (2) at rate η for every nonroot set avoiding the probes P
    (h2 : ∀ X ⊆ G.vertices \ {r}, Disjoint X P → η * (mass b X : ℝ) ≤ cut G X)
    (z : ℕ) (hz : z ∉ G.vertices) :
    -- identify A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    -- the conditioning test network on the contracted graph
    let T : Network := ⟨insert z R.vertices, R.arcs ++ (R.vertices \ {r}).toList.map
        fun v => (⟨v, z, η * b v⟩ : Arc)⟩
    -- every remaining sink side keeps its original capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... the contracted graph is conditioned at rate η ...
    Conditioned R r b η ∧
    -- ... and the single oracle test on it saturates every added arc
    cut T (O ⟨T, r, z⟩).shore = η * (mass b C : ℝ) := by sorry

end ChenCapacityTerminals.Exact.Cond
