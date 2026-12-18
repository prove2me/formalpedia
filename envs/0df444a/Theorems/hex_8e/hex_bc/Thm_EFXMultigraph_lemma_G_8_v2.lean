-- Prove2me | Theorems.hex_8e.hex_bc.Thm_EFXMultigraph_lemma_G_8_v2
-- name    : EFXMultigraph.lemma_G_8_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:56:35.206707+00:00
-- url     : https://prove2.me/theorems/8ebc20d7-c08d-5e7d-a3e6-e79f50dcd735
-- title:
--   Lemma G.8 (label-robust FP3): update rule F2
-- statement:
--   This is **Lemma G.8** (update rule (F2)) with property FP3 in its label-robust form.
--
--   Let $k,u,v$ be distinct agents and let $X$ satisfy FP1, FP3w, FP4, FP5, FP6, FP7 and the weak form FP8w of FP8: for every $k\to r$ and every $j$ weak most-resenting some $i$ with $j=v$ or $j$ resenting someone,
--   $$a_{j,r}\cup D_r(X)\preceq_r X_r .$$
--   Let $p\to q$ satisfy the preconditions of (F2). Then the allocation $X'$ obtained by (F2) satisfies the same properties with respect to $(k,u,v)$, and has strictly fewer resented agents than $X$.
--
--   **Label-robust FP3 (FP3w).** For every agent $p\neq u$: if $k$ possesses $a_{k,p}$ (i.e. $a_{k,p}\neq\emptyset$ and $X_k\cap E_{k,p}=a_{k,p}$) then $a_{k,p}=b_{p,k}$ as sets. This is the paper's FP3 read with labelled bundles: after (F1) agent $k$ holds $b_{p,k}$ from every $E_{k,p}$ ($p\ne u$), and when $b_{p,k}$ and $a_{k,p}$ are the same set the set-level predicate *possesses* cannot distinguish them (then also $b_{k,p}=a_{p,k}$, so every dumping rule produces the same sets in both branches).
--
--   This is the induction step of the second phase of main case F (Lemma G.9).
--
--
--   **Formalization Note** FP3w is written inline. It is implied by FP3 and, given FP1, equivalent to $X_k\cap E_{k,p}\in\{b_{p,k},\emptyset\}$ for all $p\notin\{u,k\}$. The set-level FP3 itself fails after (F1) when the bundles coincide; see the disproof of lemma_G_3.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, p. 62, Definition G.7 and Lemma G.8

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_8_v2 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (k u v : Fin n) (hkuv : [k, u, v].Nodup)
    (hX : FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)))
    (p q : Fin n) (hF2 : F2Pre U X p q) :
    (FP1 U (updateF2 U X p q) ∧
        (∀ p', p' ≠ u → Possesses I.graph (updateF2 U X p q) k p' (U.a k p') → U.a k p' = U.b p' k) ∧
        FP4 U (updateF2 U X p q) u v ∧ FP5 U (updateF2 U X p q) k u v ∧
        FP6 U (updateF2 U X p q) k ∧ FP7 U (updateF2 U X p q) k ∧
        (∀ r j i : Fin n, Resents U (updateF2 U X p q) k r → WeakMostResents U (updateF2 U X p q) j i →
          (j = v ∨ ∃ w, Resents U (updateF2 U X p q) j w) →
            I.v r (U.a j r ∪ Dset U (updateF2 U X p q) r) ≤ I.v r ((updateF2 U X p q) r))) ∧
      (resentedSet U (updateF2 U X p q)).card < (resentedSet U X).card := by sorry

end EFXMultigraph
