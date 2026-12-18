-- Prove2me | Theorems.hex_a4.hex_f1.Thm_EFXMultigraph_caseD_d0_poly
-- name    : EFXMultigraph.caseD_d0_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:00.984959+00:00
-- url     : https://prove2.me/theorems/a4f18210-af9b-58a4-8a7f-1b07234ed547
-- title:
--   Main case D with a single resented agent ($d=0$): polynomial-time EFX
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume $d = 0$ (so $p$ resents only $q = q_1$) and that the conclusion of Lemma E.5 holds: $X_x = a_{x,q}$ for every non-resented agent $x \ne p$, and after Update D agent $q$ resents $r_1,\dots,r_\ell$ and $p$. Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   In the paper (p. 48, after Lemma E.5) this case is settled by applying Lemma E.4 to the allocation $\hat X$ obtained by Update D, in which $q$ resents every other agent.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), paragraph after Lemma E.5 (p. 48), Lemma E.4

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

/-- Main case D with `d = 0` (the root resents a single agent) and the E.5 condition: a complete EFX allocation can be constructed in polynomial time (Lemma E.4 applied to the result of Update D). -/
theorem caseD_d0_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 0 ∧ CaseDE5Prop U X p d q l r := by sorry

end EFXMultigraph
