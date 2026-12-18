-- Prove2me | Theorems.hex_8f.hex_30.Thm_EFXMultigraph_caseD_setup_exists
-- name    : EFXMultigraph.caseD_setup_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:02.886506+00:00
-- url     : https://prove2.me/theorems/8f300715-a9b7-5d3c-9d0b-7a6dcfa9261c
-- title:
--   Main case D: the notation of Appendix E exists
-- statement:
--   Let $X$ be an allocation in main case D (Definition 3.3) in which at least one agent resents another agent. Then the notation of Appendix E is available: there are an agent $p$, an integer $d \ge 0$, distinct agents $q_1,\dots,q_{d+1}$ and distinct agents $r_1,\dots,r_\ell$ such that
--
--   1. $p$, the $q_i$ and the $r_j$ are pairwise distinct and together form the set of all agents;
--   2. an agent $x$ resents an agent $y$ if and only if $x = p$ and $y \in \{q_1,\dots,q_{d+1}\}$;
--   3. $v_p(a_{p,q_1}) \le v_p(a_{p,q_2}) \le \dots \le v_p(a_{p,q_{d+1}})$;
--   4. writing $q = q_{d+1}$, $v_q(a_{q,r_1}) \le \dots \le v_q(a_{q,r_\ell})$.
--
--   This is the setup paragraph at the beginning of Appendix E: in main case D only one resent tree is non-trivial, its root $p$ resents the agents $q_i$, and all other agents are non-resented.
--
--   **Formalization Note** The notation is the predicate `CaseDSetup` with 0-based indices (`q (Fin.last d)` is $q$).
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Appendix E (pp. 46-57), setup paragraph before Lemma E.1 (p. 46)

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

/-- In main case D with at least one resent edge, the notation of Appendix E exists: a root `p`, the agents `q 0, …, q d` it resents sorted by `v_p(a_{p,·})`, and the remaining agents `r 0, …, r (l-1)` sorted by `v_q(a_{q,·})` (`CaseDSetup`). -/
theorem caseD_setup_exists {n m : ℕ} (I : MultigraphInstance n m) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X) (h : ∃ x y : Fin n, Resents U X x y) :
    ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n),
      CaseDSetup U X p d q l r := by sorry

end EFXMultigraph
