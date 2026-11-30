-- Prove2me | Theorems.hex_cf.hex_b1.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_recursion_children
-- name    : ChenCapacityTerminals.Exact.Batch.overlapping_recursion_children
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:50.792232+00:00
-- url     : https://prove2.me/theorems/cfb183b6-65b4-59eb-abfe-2b3b54359fa1
-- title:
--   Figure 1 as a recursion step: region $\{x,1,2,3,4\}$, then child regions $\{x,1,2\}$ and $\{x,3,4\}$ in the restriction
-- statement:
--   This is one recursion step of Theorem 3.2 of the source on its Figure 1 example. The recursion reads: "To query a group of terminals, a single auxiliary flow finds a region that contains some minimum sink side for each still-uncertified member ... Split the group in half and recurse. Sibling regions can overlap substantially in vertices." Children are computed on the restriction: "When constructing a child, scan its parent once, retain arcs with heads in the child, and redirect external tails to its root." Figure 1 says: "Both child regions retain $x$."
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the Figure 1 network: root $q=0$, terminals $1,2,3,4$, nontarget $x=5$, with
--   - $q\to x$ and $q\to i$ of capacity one;
--   - $x\to i$ of capacity ten.
--
--   Use $U=5$ and a fresh supersink $z\ge6$. Then:
--   1. the top-level Lemma 3.1 call for the group $J=\{1,2,3,4\}$ returns the region $B=\{x,1,2,3,4\}$;
--   2. let $R$ be the restriction of $G$ to $B$, with vertex set $B\cup\{q\}$, the arcs with head in $B$, and external tails redirected to $q$; splitting $J$ into $J_1=\{1,2\}$ and $J_2=\{3,4\}$, the Lemma 3.1 calls in $R$ return the child regions
--   $$
--   B_1=\{x,1,2\},\qquad B_2=\{x,3,4\}.
--   $$
--
--   Both child regions retain $x$, so siblings overlap in a nontarget vertex, exactly as in Figure 1.
--
--   **Formalization Note.** $G$ is the complete arc-record network of the example's capacity matrix, as in `ChenCapacityTerminals.Exact.Batch.overlapping_regions_network`, and the supersink networks are `enclosureNetwork`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Theorem 3.2 recursion (Section 3: 'When constructing a child, scan its parent once, retain arcs with heads in the child, and redirect external tails to its root'), Section 1 ('Split the group in half and recurse. Sibling regions can overlap substantially in vertices') and Figure 1 ('Both child regions retain x').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem overlapping_recursion_children (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (z : ℕ) (hz : 6 ≤ z) :
    -- the Figure 1 network: root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- top level: one group J = {1, 2, 3, 4} at U = 5, with region B
    let B : Finset ℕ := (O ⟨enclosureNetwork G {1, 2, 3, 4} 5 z, 0, z⟩).shore.erase z
    -- the restriction to B, external tails redirected to the root
    let R : Network := ⟨insert 0 B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else 0, e.head, e.capacity⟩)⟩
    -- split the group in half and recurse in the restriction: both child regions retain x
    B = {5, 1, 2, 3, 4} ∧
    (O ⟨enclosureNetwork R {1, 2} 5 z, 0, z⟩).shore.erase z = {5, 1, 2} ∧
    (O ⟨enclosureNetwork R {3, 4} 5 z, 0, z⟩).shore.erase z = {5, 3, 4} := by sorry

end ChenCapacityTerminals.Exact.Batch
