-- Prove2me | Theorems.hex_a3.hex_65.Thm_EFXMultigraph_lemma_G_4_v2
-- name    : EFXMultigraph.lemma_G_4_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:09:31.190524+00:00
-- url     : https://prove2.me/theorems/a3656c56-6924-5995-a610-b9931cefdbcb
-- title:
--   Lemma G.4 (label-robust FP3)
-- statement:
--   This is **Lemma G.4** with property FP3 in its label-robust form FP3w.
--
--   Let $k,u,v$ be distinct agents and let $X$ satisfy FP1, FP2, FP3w, FP4 and FP5 with respect to $(k,u,v)$. Here FP3w says: for every $p\neq u$, if $k$ possesses $a_{k,p}$ then $a_{k,p}=b_{p,k}$. Suppose there is a resent edge $p\to q$ with $p\neq k$, $q$ most-resented by $p$, and
--   $$a_{p,q}\prec_p A_p(X)\cup X_p .$$
--   Then a complete EFX allocation can be constructed in polynomial time.
--
--   The construction gives $p$ the bundle $A_p(X)\cup X_p$ and applies Lemma G.1 with $(s,t)=(q,p)$. It is used in the (F1) loop of Lemma G.6.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, p. 61, Lemma G.4

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_4_v2 :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1 U X ∧ FP2 U X k ∧
        (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧
        ∃ p q : Fin n, Resents U X p q ∧ p ≠ k ∧ MostResents U X p q ∧
          I.v p (U.a p q) < I.v p (Aset U X p ∪ X p) := by sorry

end EFXMultigraph
