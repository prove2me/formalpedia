-- Prove2me | Theorems.hex_cd.hex_e4.Thm_EFXMultigraph_caseD_noResent_poly
-- name    : EFXMultigraph.caseD_noResent_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:04.714367+00:00
-- url     : https://prove2.me/theorems/cde4a272-6e9e-5b8a-ad9d-a7c0c4d1e427
-- title:
--   Main case D without resent edges: polynomial-time EFX
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3) whose resent graph has no edges: no agent $u$ resents any agent $w$, i.e. $X_u \succeq_u a_{u,w}$ for all $u \ne w$. Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the degenerate situation of main case D in which every resent tree is trivial; the condition of main case D (at most one non-trivial resent tree) then holds vacuously. Appendix E treats the case of exactly one non-trivial tree; this statement covers the remaining case so that Corollary E.14 applies to every allocation in main case D.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Definition 3.3 (main case D) and Corollary E.14 (p. 57)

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

/-- Main case D in the degenerate situation where nobody resents anybody (the condition of main case D holds vacuously): a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_noResent_poly :
    PolyTimeEFXFrom fun n m I U X => InMainCaseD U X ∧ ∀ x y : Fin n, ¬ Resents U X x y := by sorry

end EFXMultigraph
