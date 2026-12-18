-- Prove2me | Theorems.hex_90.hex_bc.Thm_EFXMultigraph_lemma_G_10_dump_v3
-- name    : EFXMultigraph.lemma_G_10_dump_v3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:34:07.451013+00:00
-- url     : https://prove2.me/theorems/90bcbae3-fb68-59c5-8a1e-a361000fc2d8
-- title:
--   Lemma G.10, dumping phase (label-robust FP3, FP8 for j ≠ k)
-- statement:
--   This is the dumping phase of **Lemma G.10** with property FP3 in its label-robust form.
--
--   Let $X$ be an allocation and $k,u,v$ distinct agents such that $X$ is not in main case A and satisfies FP9, FP1, FP3w, FP4, FP5, FP6, FP7 and FP8w. Here FP8w says: for every $k\to r$ and every agent $j\neq k$ weak most-resenting some $i$ with $j=v$ or $j$ resenting someone,
--
--   $$a_{j,r}\cup D_r(X)\preceq_r X_r .$$ Then a complete EFX allocation can be constructed from $X$ in polynomial time.
--
--   **Label-robust FP3 (FP3w).** For every agent $p\neq u$: if $k$ possesses $a_{k,p}$ (i.e. $a_{k,p}\neq\emptyset$ and $X_k\cap E_{k,p}=a_{k,p}$) then $a_{k,p}=b_{p,k}$ as sets. This is the paper's FP3 read with labelled bundles: after (F1) agent $k$ holds $b_{p,k}$ from every $E_{k,p}$ ($p\ne u$), and when $b_{p,k}$ and $a_{k,p}$ are the same set the set-level predicate *possesses* cannot distinguish them (then also $b_{k,p}=a_{p,k}$, so every dumping rule produces the same sets in both branches).
--
--   Together with Lemma G.9 and Lemma 6.1 this yields Lemma G.10 (main case F).
--
--
--   **Formalization Note** Compared with lemma_G_10_dump_v2, FP8w is only required for $j\neq k$ (the dumping argument applies FP8w only to roots $j\neq k$). FP3w is written inline. It is implied by FP3 and, given FP1, equivalent to $X_k\cap E_{k,p}\in\{b_{p,k},\emptyset\}$ for all $p\notin\{u,k\}$. The set-level FP3 itself fails after (F1) when the bundles coincide; see the disproof of lemma_G_3.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, p. 63–64, Lemma G.10 (dumping rules (i)–(v))

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_10_dump_v3 :
    PolyTimeEFXFrom fun n m I U X => ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U X ∧ ¬ CondA U X ∧
        FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)) := by sorry

end EFXMultigraph
