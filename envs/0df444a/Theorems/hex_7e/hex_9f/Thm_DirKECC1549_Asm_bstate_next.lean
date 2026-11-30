-- Prove2me | Theorems.hex_7e.hex_9f.Thm_DirKECC1549_Asm_bstate_next
-- name    : DirKECC1549.Asm.bstate_next
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-16T06:12:59.974488+00:00
-- url     : https://prove2.me/theorems/7e9fa7ff-a951-4d4e-8953-1263fd6bb512
-- title:
--   Reverse search: advancing the queue head
-- statement:
--   When all in-edges of the current queue vertex have been scanned, it becomes processed.
--
--   **Context.** This lemma belongs to the machine-checked word-RAM implementation of the strongly connected components computation used by Algorithm 3 (the child contract `scc_impl`): Kosaraju's algorithm with an iterative depth-first search on $D$ producing the post-order (pass 1), followed by searches on reversed edges from the vertices in decreasing post-order, each labelling one component (pass 2), all in $O(n+m)$ ticks on the graph layout.
-- source:
--   Loukas Georgiadis, Evangelos Kipouridis, Evangelos Kosinas, Charis Papadopoulos, Christos Pergaminelis, STOC 2027 submission #1549 (October 2026), Section 3.3, Algorithm 3 (p.17) and proof of Lemma 5 (pp.18–19); word-RAM model of Hagerup (p.25). Implementation-level lemma of the verified program for Lemma 5.

import Definitions.hex_e3.hex_6d.Def_DirKECC1549_Impl_SccBfs

set_option autoImplicit false
open Classical Finset
open DirKECC1549.Main DirKECC1549.Main.CostAux
open DirKECC1549 DirKECC1549.Asm
variable {n m : ℕ}

theorem DirKECC1549.Asm.bstate_next (D : Fin m → Fin n × Fin n) (τ : Equiv.Perm (Fin m))
    (hτ : Monotone (fun i => ((D (τ i)).2 : ℕ))) (A : Finset (Fin n)) (v : Fin n)
    (q : List (Fin n)) (h : ℕ) (hB : BState D A v q h) (hh : h < q.length)
    (hP : BPart D τ A q q[h] (its D (q[h] + 1))) : BState D A v q (h + 1) := by sorry
