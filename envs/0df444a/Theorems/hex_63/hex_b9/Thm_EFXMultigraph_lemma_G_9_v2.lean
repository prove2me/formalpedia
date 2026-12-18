-- Prove2me | Theorems.hex_63.hex_b9.Thm_EFXMultigraph_lemma_G_9_v2
-- name    : EFXMultigraph.lemma_G_9_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:35.63655+00:00
-- url     : https://prove2.me/theorems/63b96873-4af3-5c48-9e4d-a6cd29e89a8e
-- title:
--   Lemma G.9 (label-robust FP3): FP1, FP3–FP9 in polynomial time
-- statement:
--   This is **Lemma G.9** with property FP3 in its label-robust form and FP8 in its weak form.
--
--   Let $X$ be an allocation in main case F. Then one can construct in polynomial time an allocation $Y$ that either
--
--   1. is a complete EFX allocation, or
--   2. satisfies, for some three distinct agents $k,u,v$, the properties FP9, FP1, FP3w, FP4, FP5, FP6, FP7 and FP8w. Here FP8w says: for every $k\to r$ and every $j$ weak most-resenting some $i$ with $j=v$ or $j$ resenting someone, $a_{j,r}\cup D_r(Y)\preceq_r Y_r$.
--
--   **Label-robust FP3 (FP3w).** For every agent $p\neq u$: if $k$ possesses $a_{k,p}$ (i.e. $a_{k,p}\neq\emptyset$ and $X_k\cap E_{k,p}=a_{k,p}$) then $a_{k,p}=b_{p,k}$ as sets. This is the paper's FP3 read with labelled bundles: after (F1) agent $k$ holds $b_{p,k}$ from every $E_{k,p}$ ($p\ne u$), and when $b_{p,k}$ and $a_{k,p}$ are the same set the set-level predicate *possesses* cannot distinguish them (then also $b_{k,p}=a_{p,k}$, so every dumping rule produces the same sets in both branches).
--
--   The construction is Lemma G.6 followed by the (F2) loop of Lemma G.8.
--
--
--   **Formalization Note** FP3w is written inline. It is implied by FP3 and, given FP1, equivalent to $X_k\cap E_{k,p}\in\{b_{p,k},\emptyset\}$ for all $p\notin\{u,k\}$. The set-level FP3 itself fails after (F1) when the bundles coincide; see the disproof of lemma_G_3.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, pp. 62–63, Lemma G.9

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_9_v2 :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U Y ∧
        FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by sorry

end EFXMultigraph
