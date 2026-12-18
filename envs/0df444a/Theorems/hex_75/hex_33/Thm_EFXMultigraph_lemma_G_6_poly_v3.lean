-- Prove2me | Theorems.hex_75.hex_33.Thm_EFXMultigraph_lemma_G_6_poly_v3
-- name    : EFXMultigraph.lemma_G_6_poly_v3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:00.630346+00:00
-- url     : https://prove2.me/theorems/7533a05e-2edc-59f8-a24b-9816accbb296
-- title:
--   Lemma G.6 (label-robust FP3, FP8 for $j\neq k$): polynomial-time construction of FP1–FP8
-- statement:
--   This is **Lemma G.6** with property FP3 in its label-robust form.
--
--   Let $X$ be an allocation in main case F. Then one can construct in polynomial time an allocation $Y$ such that either
--
--   1. $Y$ is a complete EFX allocation, or
--   2. there are three distinct agents $k,u,v$ such that $Y$ satisfies FP1, FP2, FP3w, FP4, FP5, FP6, FP7 and FP8 with respect to $(k,u,v)$, where FP8 is required only for agents $j\neq k$:
--
--   $$\text{for all } k\to r \text{ and all } j\neq k \text{ weak most-resenting some } i:\qquad a_{j,r}\cup D_r(Y)\preceq_r Y_r.$$
--
--   **Label-robust FP3 (FP3w).** For every agent $p\neq u$: if $k$ possesses $a_{k,p}$ (i.e. $a_{k,p}\neq\emptyset$ and $X_k\cap E_{k,p}=a_{k,p}$) then $a_{k,p}=b_{p,k}$ as sets. This is the paper's FP3 read with labelled bundles: after (F1) agent $k$ holds $b_{p,k}$ from every $E_{k,p}$ ($p\ne u$), and when $b_{p,k}$ and $a_{k,p}$ are the same set the set-level predicate *possesses* cannot distinguish them (then also $b_{k,p}=a_{p,k}$, so every dumping rule produces the same sets in both branches).
--
--   The lemma is the first phase of the treatment of main case F: it repeatedly applies update rule (F1) (Lemma G.3) and, whenever one of the invariants breaks, finishes with Lemmas G.4, G.5 or D.2.
--
--
--   **FP8 for $j\neq k$.** The dumping phase (Lemma G.10, rules (iii)–(v) and the case $p=v$, $r=k$) applies FP8 only to an agent $j\neq k$ (a root different from $k$, or $j=v$). The case $j=k$ would require Lemma D.2 with $k=\ell$, which the paper does not cover.
--
--   **Formalization Note** FP3w is written inline. It is implied by FP3 and, given FP1, equivalent to $X_k\cap E_{k,p}\in\{b_{p,k},\emptyset\}$ for all $p\notin\{u,k\}$. The set-level FP3 itself fails after (F1) when the bundles coincide; see the disproof of lemma_G_3.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, Appendix G, pp. 61–62, Lemma G.6 (with Definition G.2, Lemmas G.3–G.5, D.2)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_6_poly_v3 :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1 U Y ∧ FP2 U Y k ∧
          (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
          FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
          (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
            I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by sorry

end EFXMultigraph
