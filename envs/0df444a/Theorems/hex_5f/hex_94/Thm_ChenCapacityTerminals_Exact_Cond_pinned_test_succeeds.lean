-- Prove2me | Theorems.hex_5f.hex_94.Thm_ChenCapacityTerminals_Exact_Cond_pinned_test_succeeds
-- name    : ChenCapacityTerminals.Exact.Cond.pinned_test_succeeds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:45:06.715598+00:00
-- url     : https://prove2.me/theorems/5f94c9ed-9fad-5e91-921b-f3bd6e79e924
-- title:
--   Corollary 4.1: after pinning $A\supseteq P$ the graph is conditioned at $L/(C_dt)$ and the one-flow test succeeds
-- statement:
--   This is Corollary 4.1 together with the claim "Every conditioning test succeeds by Corollary 4.1" in the proof of Theorem 1.1. Corollary 4.1 reads: "If $L\le\lambda$, identifying $P_d\cup\{r\}$ and any further vertices to a common root yields a graph conditioned for the surviving original masses at rate $\eta_d$ ... Every remaining sink side has exactly its original capacity."
--
--   Let $G$ be a prepared rooted network with root $r$ on $n$ vertices. Let $1\le d\le n$, $t\ge1$, rational $L>0$ with $L\le\lambda$, and let $c$ be a legal construction with terminal set $P$. Let $A\supseteq P$ be any pinned set. Put $C=V\setminus(A\cup\{r\})$, let $R$ be the graph obtained by identifying $A\cup\{r\}$ to the root (the restriction to $C$), and put $\eta=L/(C_dt)$ with $C_d=4d(3+\lceil\log_2n\rceil)$. Then:
--   1. every $X\subseteq C$ has the same cut value in $R$ as in $G$;
--   2. $R$ is conditioned at rate $\eta$ for the surviving masses: $\eta\,b(X)\le f_R(X)$ for all $X\subseteq C$;
--   3. the one-flow conditioning test succeeds: there is a flow $0\le g\le c_R$ from the root that delivers exactly $\eta\,b(v)$ to every surviving vertex $v$.
--
--   **Formalization Note.** $R$ is written explicitly as a mission `Network` on `insert r C`, with outside tails redirected to $r$. $C_d$ is `terminalCoefficient n d`, conditioning is `Conditioned`, and flows are bounded by `weight`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, Corollary 4.1 and its proof, the conditioning test after it, and the proof of Theorem 1.1: 'Every conditioning test succeeds by Corollary 4.1'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cond

theorem pinned_test_succeeds (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L) (ht : 1 ≤ t)
    (hc : LegalConstruction G r d L b t c) (hlower : RootLowerBound G r L)
    -- any pinned set A containing the terminals P
    (A : Finset ℕ) (hA : c.terminals G r ((L : ℝ) / (4 * d)) b t ⊆ A) :
    -- the surviving region and the graph obtained by identifying A ∪ {r} to the root
    let C : Finset ℕ := G.vertices \ (A ∪ {r})
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    let η : ℝ := (L : ℝ) / ((terminalCoefficient G.vertices.card d : ℝ) * t)
    -- every remaining sink side keeps its original capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... the contracted graph is conditioned at rate η ...
    Conditioned R r b η ∧
    -- ... and the one-flow conditioning test succeeds
    ∃ g : ℕ → ℕ → ℝ, (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      ∀ v ∈ R.vertices \ {r},
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = η * b v := by sorry

end ChenCapacityTerminals.Exact.Cond
