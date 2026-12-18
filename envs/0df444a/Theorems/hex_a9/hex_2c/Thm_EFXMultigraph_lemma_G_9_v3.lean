-- Prove2me | Theorems.hex_a9.hex_2c.Thm_EFXMultigraph_lemma_G_9_v3
-- name    : EFXMultigraph.lemma_G_9_v3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:34:09.497534+00:00
-- url     : https://prove2.me/theorems/a92c1075-7a3c-51bb-a7b4-f67c7f242cbd
-- title:
--   Main case F: reaching FP1, FP3w, FP4–FP7, FP8w, FP9 in polynomial time ($j\neq k$ in FP8)
-- statement:
--   Let $X$ be an allocation in main case F (Definition 3.3) of a multigraph instance with cancelable valuations. Then we can construct, in polynomial time in the value-oracle model, an allocation $Y$ which is either a complete EFX allocation, or satisfies FP1, FP3w, FP4–FP7, FP8w and FP9 with respect to three distinct agents $(k,u,v)$.
--
--   Properties FP1–FP9 are those of Appendix G (p. 59) with respect to agents $(k,u,v)$: FP1 $X$ is height-one; FP3w for every $p\neq u$, if $k$ possesses $a_{k,p}$ then $a_{k,p}=b_{p,k}$ (as sets; label-robust form of FP3); FP4 $v$ weak most-resents $u$ and $a_{v,u}$ is a most valuable unit bundle for $v$; FP5 $X_u \succeq_u (A_u(X)\setminus(E_{u,v}\cup E_{u,k}))\cup b_{v,u}\cup a_{u,k}$; FP6 $X_r\succeq_r A_r(X)\cup b_{k,r}$ for all $k\to r$; FP7 for all $j\to i$ with $j\neq k$, $a_{j,k}\cup D_k(X)\preceq_k X_k$ or $k$ possesses $a_{k,j}$; FP9 $A_q(X)\cup b_{p,q}\preceq_q X_q$ for all $p\to q$.
--
--   **FP8 (restricted form, FP8w).** For every $k\to r$ and every agent $j\neq k$ that weak most-resents some agent and either equals $v$ or resents some agent,
--   $$a_{j,r}\cup D_r(X)\preceq_r X_r.$$
--   The paper's FP8 quantifies over every weak most-resenting $j$; the dumping phase of Lemma G.10 (rules (v) and the case $p=v$, $r=k$, p. 63–64) only uses FP8 for such $j$ (roots that resent somebody, and $v$). The restriction is needed because update F2 may turn a resented agent into a new non-resenting root that weak most-resents somebody, for which the paper's argument for FP8 does not apply.
--
--   This is Lemma G.9 with FP8 replaced by FP8w (the form that survives update F2).
-- source:
--   arXiv:2606.18665v1, Appendix G, Lemma G.9 (p. 62); FP1–FP9 on p. 59

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem lemma_G_9_v3 :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U Y ∧
        FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by sorry

end EFXMultigraph
