-- Prove2me | Theorems.hex_b0.hex_ff.Thm_EFXMultigraph_caseD_dual_poly
-- name    : EFXMultigraph.caseD_dual_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:10.890403+00:00
-- url     : https://prove2.me/theorems/b0ff720d-45b3-52fe-9dd1-bfb479ce0c9c
-- title:
--   Main case D: failure of the dual condition gives polynomial-time EFX
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume $\ell \ge 1$, that the conclusion of Lemma E.5 holds, and that the dual condition (items 3 and 4 of Corollary E.6) fails: either
--   $$a_{r_j,q} \prec_{r_j} b_{q,r_j} \cup \bigcup_{u \ne r_j,q} a_{r_j,u} \quad\text{for some } 1 < j \le \ell,$$
--   or
--   $$a_{p,q} \prec_p b_{q,p} \cup \bigcup_{j\in[\ell]} a_{p,r_j} \cup \bigcup_{i\in[d]} b_{q_i,p}.$$
--   Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   In the paper the dual condition is obtained by applying Lemma E.1 to the allocation $\hat X$ produced by Update D, in which $q$ is the root, resenting $r_1,\dots,r_\ell$ and (last) $p$.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Corollary E.6 (p. 49), items 3-4, via Lemma E.1 and Observation E.3

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Main case D with `ℓ ≥ 1`, the E.5 condition, and failure of the dual condition (items 3–4 of Corollary E.6): a complete EFX allocation can be constructed in polynomial time (Lemma E.1 applied to the result of Update D). -/
theorem caseD_dual_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ l ∧ CaseDE5Prop U X p d q l r ∧ ¬ CaseDDualExplicit U p d q l r := by sorry

end EFXMultigraph
