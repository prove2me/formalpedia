-- Prove2me | Theorems.hex_5f.hex_d6.Thm_ChenCapacityTerminals_Exact_Batch_leaf_flow_original_value
-- name    : ChenCapacityTerminals.Exact.Batch.leaf_flow_original_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:23:14.34971+00:00
-- url     : https://prove2.me/theorems/5fd6a450-b40a-51e8-a914-0f946c56c4eb
-- title:
--   Theorem 3.2 leaf step: one flow in the restriction $D|C$ has the original pair value and an original minimum side
-- statement:
--   This is the leaf step in the proof of Theorem 3.2 (Conditioned terminal batching): "A singleton call runs a fixed-pair minimum cut in that graph and reports the capped result. ... By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$. Thus a cut reported at a leaf has the original pair value." The construction note adds: "Its flow value already equals their original cost."
--
--   Let $D$ be a valid loopless directed network on the vertex set $V$ with root $r$, and let $C\subseteq V$ be a region of nonroots. Form the restriction $D|C$: keep the arcs with heads in $C$ and redirect their tails outside $C$ to $r$. Let $t$ be a terminal with a minimum $r$-to-$t$ sink side $X\subseteq C$ in $D$, so $\lambda(r,t)=f_D(X)$. Then a single maximum $r$-to-$t$ flow in $D|C$, of value $\mathrm{val}$, satisfies:
--   1. $\mathrm{val}=f_D(X)=\lambda(r,t)$, the original pair value;
--   2. the minimum cut of that flow has a sink side $Y\subseteq C$ that is a minimum $r$-to-$t$ sink side of the **original** network $D$, with $f_D(Y)=\mathrm{val}$.
--
--   **Formalization Note.** The restriction is written explicitly as a mission `Network` on `insert r C`. Flows are functions on ordered pairs bounded by `weight`, and minimum sides are the mission predicate `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'A singleton call runs a fixed-pair minimum cut in that graph ... Thus a cut reported at a leaf has the original pair value' and 'Its flow value already equals their original cost'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem leaf_flow_original_value (G : Network) (r t : ℕ) (C X : Finset ℕ) (hG : G.Valid)
    (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head) (hr : r ∉ C) (hC : C ⊆ G.vertices)
    (hX : OptimalPair G r t X) (hXC : X ⊆ C) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root r
    let R : Network := ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩
    ∃ (val : ℝ) (g : ℕ → ℕ → ℝ) (Y : Finset ℕ),
      -- one r-to-t flow in the restriction, of value val ...
      (∀ u v, 0 ≤ g u v ∧ g u v ≤ weight R {u} {v}) ∧
      (∀ v ∈ R.vertices, v ≠ r → v ≠ t →
        (R.vertices.sum fun u => g u v) - (R.vertices.sum fun w => g v w) = 0) ∧
      (R.vertices.sum fun u => g u t) - (R.vertices.sum fun w => g t w) = val ∧
      -- ... equal to the original pair value λ(r, t) = f(X) ...
      val = cut G X ∧
      -- ... and its minimum cut is an original minimum r-to-t sink side inside the region
      Y ⊆ C ∧ OptimalPair G r t Y ∧ cut G Y = val := by sorry

end ChenCapacityTerminals.Exact.Batch
