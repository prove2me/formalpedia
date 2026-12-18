-- Prove2me | Theorems.hex_56.hex_54.Thm_EFXMultigraph_caseD_E13_poly
-- name    : EFXMultigraph.caseD_E13_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:07.121304+00:00
-- url     : https://prove2.me/theorems/56546b74-f943-586d-b038-27ce14143b74
-- title:
--   Lemma E.13 in polynomial time ($n = 4$)
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume $d = 1$ and $\ell = 1$, so that there are exactly four agents $p, q_1, q, r_1$, and that the conclusions of Lemma E.1, Lemma E.5, Corollary E.6 (items 3–4) and Lemma E.8 hold. Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of Lemma E.13; its proof distinguishes cases using $Y = \mathrm{MinimalGreater}_q(E_{v,q}, a_{q,p})$ (Definition E.11, Lemma E.12).
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.13 (pp. 54-57)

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

/-- Lemma E.13, polynomial-time form: in main case D with `d = 1`, `ℓ = 1` (so `n = 4`) and the conclusions of Lemmas E.1, E.5, E.8 and Corollary E.6, a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_E13_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          d = 1 ∧ l = 1 ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r := by sorry

end EFXMultigraph
