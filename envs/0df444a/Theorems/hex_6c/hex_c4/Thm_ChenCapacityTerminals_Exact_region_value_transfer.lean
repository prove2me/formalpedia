-- Prove2me | Theorems.hex_6c.hex_c4.Thm_ChenCapacityTerminals_Exact_region_value_transfer
-- name    : ChenCapacityTerminals.Exact.region_value_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:46.632658+00:00
-- url     : https://prove2.me/theorems/6cc4253e-adf8-556b-a0c3-bf2ffb16093c
-- title:
--   Pair values transfer to a region containing an optimal side
-- statement:
--   This is the inductive step "each remaining terminal has a minimum side of the same value in its current region as in $D$" from the proof of Theorem 3.2.
--
--   Let $G$ be a valid network with root $r$, let $C\subseteq V(G)$ be a region with $r\notin C$, and let $G_C$ be the restriction that keeps the arcs with head in $C$ and redirects tails outside $C$ to $r$. Let $t$ be a terminal, and suppose $t$ has a minimum $r$–$t$ sink side $X$ in $G$ with $X\subseteq C$. (Lemma 3.1 supplies such an $X$ inside an enclosure for every terminal of the enclosure.) Then:
--
--   1. $X$ is also a minimum $r$–$t$ sink side in $G_C$;
--   2. every minimum $r$–$t$ sink side $Y$ of $G_C$ is a minimum $r$–$t$ sink side of $G$, and
--   $$\mathrm{cut}_G(Y)=\mathrm{cut}_G(X)=\lambda_G(r,t).$$
--
--   So a fixed-pair call in the region returns a cut of the original pair value, which is how the leaves of the recursion report exact values.
--
--   **Formalization Note** `OptimalPair H r t X` means $X\subseteq V(H)$, $X\neq\emptyset$, $r\notin X$, $t\in X$, and $\mathrm{cut}_H(X)$ is minimal among such sets. The proof uses the published theorem `redirect_restriction` (cuts of subsets of $C$ are preserved).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D. Thus a cut reported at a leaf has the original pair value.'

import Definitions.hex_8a.hex_2c.Def_ChenCapacityTerminals_Exact_Network

set_option autoImplicit false
open ChenCapacityTerminals.Exact

theorem ChenCapacityTerminals.Exact.region_value_transfer (G : Network) (r t : ℕ) (C X : Finset ℕ) (hG : G.Valid) (hr : r ∉ C)
    (hC : C ⊆ G.vertices) (hX : OptimalPair G r t X) (hXC : X ⊆ C) :
    OptimalPair ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t X ∧
    ∀ Y, OptimalPair ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t Y →
      OptimalPair G r t Y ∧ cut G Y = cut G X := by sorry
