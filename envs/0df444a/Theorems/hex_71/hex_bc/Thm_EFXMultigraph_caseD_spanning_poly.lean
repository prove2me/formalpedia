-- Prove2me | Theorems.hex_71.hex_bc.Thm_EFXMultigraph_caseD_spanning_poly
-- name    : EFXMultigraph.caseD_spanning_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:00.967325+00:00
-- url     : https://prove2.me/theorems/71bc25c8-cc33-584e-af90-5faab2d881a7
-- title:
--   Lemma E.4 in polynomial time (one spanning resent star)
-- statement:
--   Let $X$ be a simple height-one allocation (Definition 2.10) in which some agent $p$ resents every other agent, i.e. there is only one resent tree and no vertex outside it ($\ell = 0$ in the notation of Appendix E). Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of Lemma E.4, which is used for $X$ when $\ell = 0$ and, by duality, for the allocation $\hat X$ obtained by Update D when $d = 0$.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.4 (p. 47)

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

/-- Lemma E.4, polynomial-time form: if `X` is simple height-one and some agent `p` resents every other agent, a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_spanning_poly :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ ∃ p : Fin n, ∀ x, x ≠ p → Resents U X p x := by sorry

end EFXMultigraph
