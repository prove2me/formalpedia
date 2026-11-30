-- Prove2me | Theorems.hex_5c.hex_6b.Thm_ChenCapacityTerminals_Exact_Batch_recursion_step_invariant
-- name    : ChenCapacityTerminals.Exact.Batch.recursion_step_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:40.174523+00:00
-- url     : https://prove2.me/theorems/5c6bc7f6-b3c9-5621-b4df-b9aae31478ce
-- title:
--   Theorem 3.2 induction step: surviving terminals keep their original minimum sides and values in the restriction to $B$
-- statement:
--   This is one step of the induction in the proof of Theorem 3.2 (Conditioned terminal batching): "For each half $J_i$, compute its minimizing region $B_i$ in the current graph by Lemma 3.1. Mark $J_i\setminus B_i$ as certified. If $J_i\cap B_i$ is nonempty, recurse with that list on the restriction to $B_i$. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$."
--
--   Let $D$ be a valid directed network on $V$ with root $q$, let $J$ be a group of terminals and $U\ge0$. Let $B\subseteq V\setminus\{q\}$ minimize $f_D(X)-U|J\cap X|$ over all sets of nonroots. Let $D|B$ be the restriction to $B$: keep the arcs with heads in $B$ and redirect their outside tails to $q$. Let $t\in J\cap B$ be a surviving terminal and $X$ a minimum $q$-to-$t$ sink side of $D$. Then:
--   1. $X\cap B$ is again a minimum $q$-to-$t$ sink side of $D$, it lies inside $B$, and $f_D(X\cap B)=f_D(X)$;
--   2. $X\cap B$ is also a minimum $q$-to-$t$ sink side of the restriction $D|B$;
--   3. every minimum $q$-to-$t$ sink side $Y$ of $D|B$ is a minimum sink side of $D$ with $f_D(Y)=f_D(X)$.
--
--   So the recursive call on $D|B$ sees the original pair value of every surviving terminal, and the side it returns is an original optimum.
--
--   **Formalization Note.** The restriction is written explicitly as a mission `Network` on `insert q B`. Minimum sides are the mission predicate `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'If J_i ∩ B_i is nonempty, recurse with that list on the restriction to B_i. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem recursion_step_invariant (G : Network) (hV : G.Valid) (q : ℕ) (J B : Finset ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hBV : B ⊆ G.vertices \ {q})
    -- B minimizes f(X) - U |J ∩ X| over all sets of nonroots
    (hB : ∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card)
    (t : ℕ) (htJ : t ∈ J) (htB : t ∈ B) (X : Finset ℕ) (hX : OptimalPair G q t X) :
    -- the restriction to B (arcs with heads in B, external tails redirected to q)
    let R : Network := ⟨insert q B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else q, e.head, e.capacity⟩)⟩
    -- t has an original minimum side inside B ...
    OptimalPair G q t (X ∩ B) ∧ X ∩ B ⊆ B ∧ cut G (X ∩ B) = cut G X ∧
    -- ... which stays a minimum side in the restriction, and every minimum side found in the
    -- restriction is an original minimum side of the same value
    OptimalPair R q t (X ∩ B) ∧
    ∀ Y, OptimalPair R q t Y → OptimalPair G q t Y ∧ cut G Y = cut G X := by sorry

end ChenCapacityTerminals.Exact.Batch
