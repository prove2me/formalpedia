-- Prove2me | Theorems.hex_79.hex_ae.Thm_ChenCapacityTerminals_Exact_AppB_tight_base_pins
-- name    : ChenCapacityTerminals.Exact.AppB.tight_base_pins
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:16.64523+00:00
-- url     : https://prove2.me/theorems/79aeda9f-9445-5fad-814a-ab766793f24e
-- title:
--   Prop. B.1: once the base arcs already pay $L=2k$, every other positive arc into a side of cost $\le L$ has its tail inside
-- statement:
--   This formalizes the last step of the uniqueness argument in the proof of Proposition B.1 of the source, "The optimal cut": "With all seeds present the base arcs already cost $L$. An omitted seed leaf pays its return. An omitted block pays $a_i\to x$ ... Once a block is present each omitted leaf pays its return."
--
--   Let $G$ be a valid network, meaning every arc has endpoints in the vertex set and nonnegative capacity. Let $X$ be a vertex set whose cut $f(X)$, the capacity entering $X$, satisfies $f(X)\le L$.
--   1. Let $T$ be a set of arc records of $G$, each entering $X$, with total capacity at least $L$. Then $f(X)=L$, and every other arc $u\to v$ of $G$ with positive capacity and $v\in X$ has $u\in X$.
--   2. In particular, suppose there are $k$ copies with pairwise distinct seeds $x_c\in X$ and vertices $q_c\notin X$. Suppose also that $G$ has the base arcs $q_c\to x_c$ of capacity $2$, and $L=2k$. Then every arc of positive capacity entering a vertex of $X$, other than the base arcs, has its tail in $X$.
--
--   In Proposition B.1, item 2 is applied repeatedly to a side of cost at most $L$ containing all seeds:
--   - the unit return from each seed leaf to $x$ forces every seed leaf into the side;
--   - the unit arc $a_i\to x$ forces each $a_i$ in;
--   - the heavy cycle forces the whole block $W_i$ in;
--   - the returns from block leaves force those leaves in.
--
--   Thus the side contains the optimal side $X$ of the source, which is uniqueness from above.
--
--   **Formalization Note.** The cut is the mission's `cut G X`. Families of arcs are finite sets of arc-record values, so parallel identical records are counted once. This only weakens the lower bound used.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1, 'The optimal cut' (p. 15: 'Only the k arcs q -> x enter X, of total capacity 2k = L ... With all seeds present the base arcs already cost L. An omitted seed leaf pays its return. An omitted block pays a_i -> x ... Once a block is present each omitted leaf pays its return').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact Finset

namespace ChenCapacityTerminals.Exact.AppB

theorem tight_base_pins (G : Network) (hG : G.Valid) (X : Finset ℕ) (L : ℝ) (hcut : cut G X ≤ L) :
    -- if a family T of arc records entering X already pays L, the cut equals L and every other
    -- arc of positive capacity with head in X has its tail in X ...
    (∀ T : Finset Arc, (∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X) →
      L ≤ ∑ a ∈ T, a.capacity →
      cut G X = L ∧ ∀ e ∈ G.arcs, e ∉ T → 0 < e.capacity → e.head ∈ X → e.tail ∈ X) ∧
    -- ... in particular, with all k seeds in X, every q outside X and L = 2k, the k base arcs
    -- q → x of capacity two pin the tail of every other positive arc into X
    (∀ (k : ℕ) (x q : ℕ → ℕ), Set.InjOn x (range k) → L = 2 * k →
      (∀ c < k, x c ∈ X ∧ q c ∉ X ∧ (⟨q c, x c, 2⟩ : Arc) ∈ G.arcs) →
      ∀ e ∈ G.arcs, (∀ c < k, e ≠ ⟨q c, x c, 2⟩) → 0 < e.capacity → e.head ∈ X → e.tail ∈ X) := by sorry

end ChenCapacityTerminals.Exact.AppB
