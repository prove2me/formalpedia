-- Prove2me | Theorems.hex_91.hex_4a.Thm_EFXMultigraph_lemma_G_10_dump_w
-- name    : EFXMultigraph.lemma_G_10_dump_w
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:31.990288+00:00
-- url     : https://prove2.me/theorems/914aaac7-5c1b-5374-93d7-e7137e9997a0
-- title:
--   Main case F: the final dumping phase (FP8w version)
-- statement:
--   Let $X$ be an allocation of a multigraph instance with cancelable valuations which does not satisfy condition A and satisfies FP1, FP3–FP7, FP8w and FP9 with respect to three distinct agents $(k,u,v)$. Then a complete EFX allocation can be constructed in polynomial time (value-oracle model).
--
--   Properties FP1–FP9 are those of Appendix G (p. 59) with respect to agents $(k,u,v)$: FP1 $X$ is height-one; FP3 $k$ possesses no $a_{k,p}$ with $p\neq u$; FP4 $v$ weak most-resents $u$ and $a_{v,u}$ is a most valuable unit bundle for $v$; FP5 $X_u \succeq_u (A_u(X)\setminus(E_{u,v}\cup E_{u,k}))\cup b_{v,u}\cup a_{u,k}$; FP6 $X_r\succeq_r A_r(X)\cup b_{k,r}$ for all $k\to r$; FP7 for all $j\to i$ with $j\neq k$, $a_{j,k}\cup D_k(X)\preceq_k X_k$ or $k$ possesses $a_{k,j}$; FP9 $A_q(X)\cup b_{p,q}\preceq_q X_q$ for all $p\to q$.
--
--   **FP8 (restricted form, FP8w).** For every $k\to r$ and every agent $j$ that weak most-resents some agent and either equals $v$ or resents some agent,
--   $$a_{j,r}\cup D_r(X)\preceq_r X_r.$$
--   The paper's FP8 quantifies over every weak most-resenting $j$; the dumping phase of Lemma G.10 (rules (v) and the case $p=v$, $r=k$, p. 63–64) only uses FP8 for such $j$ (roots that resent somebody, and $v$). The restriction is needed because update F2 may turn a resented agent into a new non-resenting root that weak most-resents somebody, for which the paper's argument for FP8 does not apply.
--
--   This is the dumping phase in the proof of Lemma G.10 (rules (i)–(v) and its correctness argument).
-- source:
--   arXiv:2606.18665v1, Appendix G, proof of Lemma G.10 (pp. 63–64); FP1–FP9 on p. 59

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_10_dump_w :
    PolyTimeEFXFrom fun n m I U X => ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U X ∧ ¬ CondA U X ∧
        FP1 U X ∧ FP3 U X k u ∧ FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)) := by sorry

end EFXMultigraph
