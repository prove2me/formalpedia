-- Prove2me | Theorems.hex_8e.hex_09.Thm_ChenCapacityTerminals_Exact_Batch_child_region_conditioned_size
-- name    : ChenCapacityTerminals.Exact.Batch.child_region_conditioned_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:11:48.891072+00:00
-- url     : https://prove2.me/theorems/8e099ced-f954-5922-bab7-fc043ed47205
-- title:
--   Theorem 3.2 depth charge: the child $D|B$ of Lemma 3.1 is conditioned and has size $\le 1+(U/\eta)\,|J\cap B|$
-- statement:
--   This is the size charge of a recursive call in the proof of Theorem 3.2: "A current region with $j$ surviving labels has size at most $1+(U/\eta)j$ by the third part of Lemma 3.1 in its parent." It is combined with the fact that the child "inherits (3)", so the recursion can continue at the same rate.
--
--   Let $D$ be a valid loopless directed network on $V$ with root $q\in V$. Let the masses satisfy $b(v)\ge1+\deg^-(v)$ at every nonroot, and suppose $D$ is conditioned at rate $\eta>0$ (inequality (3)). Let $J\subseteq V\setminus\{q\}$ be a group of terminals and $U\ge0$. Then the region $B\subseteq V\setminus\{q\}$ returned by the one-flow computation of Lemma 3.1 satisfies:
--   1. $B$ minimizes $f_D(X)-U|J\cap X|$ over all sets of nonroots;
--   2. the child network $D|B$ is again conditioned at rate $\eta$;
--   3. with $j=|J\cap B|$ surviving labels,
--   $$\mathrm{size}(D|B)\ \le\ 1+\frac U\eta\,j .$$
--
--   **Formalization Note.** $D|B$ is the mission `Network` on `insert q B` with outside tails redirected to $q$. The size counts vertices plus arc records.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'A current region with j surviving labels has size at most 1+(U/eta)j by the third part of Lemma 3.1 in its parent', with the restriction paragraph ('inherits (3)').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem child_region_conditioned_size (G : Network) (hV : G.Valid) (hloop : ∀ e ∈ G.arcs, e.tail ≠ e.head)
    (q : ℕ) (hq : q ∈ G.vertices) (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {q})
    (U : ℝ) (hU : 0 ≤ U) (b : ℕ → ℕ) (hb : ∀ v ∈ G.vertices, v ≠ q → 1 + indegree G v ≤ b v)
    (η : ℝ) (hη : 0 < η) (hcond : Conditioned G q b η) :
    -- the restriction to a region B (arcs with heads in B, external tails redirected to q)
    let Rst : Finset ℕ → Network := fun B => ⟨insert q B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else q, e.head, e.capacity⟩)⟩
    -- the region B returned by the one-flow computation of Lemma 3.1 ...
    ∃ B : Finset ℕ, B ⊆ G.vertices \ {q} ∧
      (∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) ∧
      -- ... yields a child network that is conditioned at the same rate ...
      Conditioned (Rst B) q b η ∧
      -- ... and whose size is at most 1 + (U / η) j for its j = |J ∩ B| surviving labels
      ((Rst B).size : ℝ) ≤ 1 + U / η * (J ∩ B).card := by sorry

end ChenCapacityTerminals.Exact.Batch
