-- Prove2me | Theorems.hex_74.hex_f2.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_every_recursion_node
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_every_recursion_node
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:57.150651+00:00
-- url     : https://prove2.me/theorems/74f2d94f-c948-53e1-8ded-c151adfdd112
-- title:
--   Figure 1, the whole recursion: in every restriction containing $x$, regions are $\{x\}\cup J$ and each leaf reports $f(\{t,x\})=2$
-- statement:
--   This runs the whole Theorem 3.2 recursion of the source on its Figure 1 example. Every node and every leaf is described. The recursion reads: "A singleton call runs a fixed-pair minimum cut in that graph and reports the capped result. Otherwise split $J$ into two halves. For each half $J_i$, compute its minimizing region $B_i$ in the current graph by Lemma 3.1. ... If $J_i\cap B_i$ is nonempty, recurse with that list on the restriction to $B_i$. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$." For Figure 1 the source notes: "Both child regions retain $x$."
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Let $z\ge6$ be a fresh supersink. Let $C\subseteq\{1,2,3,4,5\}$ be any region containing $x$, and let $R$ be the restriction of $G$ to $C$: vertex set $C\cup\{q\}$, the arcs with head in $C$, external tails redirected to $q$. Then:
--   1. for every nonempty group $J$ of terminals in $C$, the Lemma 3.1 oracle call in $R$ at $U=5$ returns the region $\{x\}\cup J$;
--   2. for every terminal $t\in C$, the side $\{t,x\}$ is a minimum $q$-to-$t$ sink side of $R$, of value
--   $$
--   f_R(\{t,x\})=2,
--   $$
--   which is the terminal's value in $G$.
--
--   Starting from $C=\{x,1,2,3,4\}$, every region produced by the recursion therefore contains $x$, and item 1 applies again at every depth. Every leaf reports the original value $2$.
--
--   **Formalization Note.** The restriction is written as in `ChenCapacityTerminals.Exact.redirect_restriction`, and the supersink network is `enclosureNetwork R J 5 z`. $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Theorem 3.2 (p. 8: 'A singleton call runs a fixed-pair minimum cut ... recurse with that list on the restriction to B_i. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D'), 'Overlapping regions' and Figure 1 (pp. 7-8).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_every_recursion_node (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- every recursion node: a region C containing x, and its restriction R (external tails to q)
    ∀ C ⊆ ({1, 2, 3, 4, 5} : Finset ℕ), 5 ∈ C →
      let R : Network := ⟨insert 0 C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else 0, e.head, e.capacity⟩)⟩
      -- the Lemma 3.1 call at U = 5 for any nonempty group J of its terminals returns {x} ∪ J ...
      (∀ J ⊆ C.erase 5, J.Nonempty → (O ⟨enclosureNetwork R J 5 z, 0, z⟩).shore.erase z = insert 5 J) ∧
      -- ... and at a leaf {t}, the sink side {t, x} is a minimum q-to-t side of the restriction,
      -- of the original value two
      (∀ t ∈ C.erase 5, OptimalPair R 0 t {t, 5} ∧ cut R {t, 5} = 2) := by sorry

end ChenCapacityTerminals.Exact.Batch
