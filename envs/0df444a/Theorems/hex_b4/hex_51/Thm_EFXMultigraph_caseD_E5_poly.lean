-- Prove2me | Theorems.hex_b4.hex_51.Thm_EFXMultigraph_caseD_E5_poly
-- name    : EFXMultigraph.caseD_E5_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:06.359673+00:00
-- url     : https://prove2.me/theorems/b4519f74-45c1-567c-adee-f98b442136ed
-- title:
--   Lemma E.5 in polynomial time (failure of the E.5 condition)
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume that the conclusion of Lemma E.5 fails, i.e. either some non-resented agent $x \ne p$ has $X_x \ne a_{x,q}$, or after Update D (Definition E.2) agent $q$ does not resent some agent among $r_1,\dots,r_\ell, p$. Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of Lemma E.5; afterwards one may assume $X_{r_j} = a_{r_j,q}$ for all $j$ and that in $\hat X$ agent $q$ resents $r_1,\dots,r_\ell$ and $p$.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.5 (p. 48)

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

/-- Lemma E.5, polynomial-time form: in main case D, if the conclusion of Lemma E.5 fails, a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_E5_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          ¬ CaseDE5Prop U X p d q l r := by sorry

end EFXMultigraph
