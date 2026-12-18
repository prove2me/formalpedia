-- Prove2me | Theorems.hex_a5.hex_f4.Thm_EFXMultigraph_caseD_E10_poly
-- name    : EFXMultigraph.caseD_E10_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:14.843985+00:00
-- url     : https://prove2.me/theorems/a5f43ed4-3b60-554b-923a-cd143a4fecee
-- title:
--   Lemma E.10 in polynomial time ($d \ge 2$)
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3). Use the notation of Appendix E: $p$ is the unique agent that resents anybody, it resents exactly $q_1,\dots,q_k$ (sorted increasingly by $v_p(a_{p,q_i})$, $q = q_k$, $d = k-1$), and the remaining agents $r_1,\dots,r_\ell$ are sorted increasingly by $v_q(a_{q,r_j})$. Assume $d \ge 2$ and $\ell \ge 1$, and that the conclusions of Lemma E.1, Lemma E.5, Corollary E.6 (items 3–4), Lemma E.8 and Lemma E.9 all hold; in particular
--   $$a_{r_1,q} \cup b_{p,r_1} \cup \bigcup_{i\in[d]} b_{q_i,r_1} \succ_{r_1} b_{q,r_1} \cup a_{r_1,p} \cup \bigcup_{i\in[d]} a_{r_1,q_i}, \qquad b_{p,q_1} \cup a_{q_1,q_d} \cup a_{q_1,q} \preceq_{q_1} a_{q_1,p} \cup b_{q_d,q_1} \cup b_{q,q_1}.$$
--   Then a complete EFX allocation can be constructed in polynomial time: there is a single algorithm that reads the multigraph, the unit-bundle tables $a_{i,j}, b_{i,j}$ and the allocation $X$, accesses the valuations only through value queries, makes at most polynomially many (in $n+m$) queries, and outputs a complete EFX allocation whenever the hypotheses hold on a cancelable instance.
--
--   This is the algorithmic content of the proof of Lemma E.10 (after its reduction to $d \ge 2$ by duality): agent $q_d$ takes $\mathrm{Choose}(q_d)$, $p$ takes $a_{p,q_d}$, and an explicit dumping phase completes the allocation.
--
--   **Formalization Note** Stated with `PolyTimeEFXFrom`; the notation of Appendix E is `CaseDSetup` (0-based indices: `q (Fin.last d)` is $q = q_k$). The named conditions `CaseDE1Prop`, `CaseDE5Prop`, `CaseDE8Ineq`, `CaseDE9Ineq` and `CaseDDualExplicit` are the conclusions of Lemma E.1, Lemma E.5, Lemma E.8, Lemma E.9 and Corollary E.6 (items 3–4). This is a piece of the polynomial-time decomposition of Corollary E.14.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), Lemma E.10 (pp. 52-54)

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

/-- Lemma E.10, polynomial-time form: in main case D with `d ≥ 2`, `ℓ ≥ 1` and the conclusions of Lemmas E.1, E.5, E.8, E.9 and Corollary E.6, a complete EFX allocation can be constructed in polynomial time. -/
theorem caseD_E10_poly :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          2 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r ∧ CaseDE9Ineq U X p d q := by sorry

end EFXMultigraph
