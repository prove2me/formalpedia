-- Prove2me | Theorems.hex_cd.hex_d0.Thm_IdentifyControl_theorem_C_1_hard
-- name    : IdentifyControl.theorem_C_1_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:07.493335+00:00
-- url     : https://prove2.me/theorems/cdd08d0b-4d41-53a0-8c33-e569fac51203
-- title:
--   Forbidden Pairs Path Interdiction is $\Sigma^p_2$-hard on DAGs with all arcs on valid paths
-- statement:
--   **Hardness part of Theorem C.1, restricted version.** Every language in $\Sigma^p_2$ reduces in polynomial time to Forbidden Pairs $s$-$t$-Path Interdiction. Moreover, the reduction can be chosen so that every output instance satisfies:
--
--   1. $D$ is a directed acyclic graph;
--   2. every arc $e\in E$ lies on some $s$-$t$-path $P\in\mathcal P_{\mathcal F}$, i.e. a path containing no forbidden pair completely.
--
--   Here an instance $(D,s,t,\mathcal F,k)$ is a yes-instance when some $S\subseteq E$ with $|S|\le k$ meets every $P\in\mathcal P_{\mathcal F}$.
--
--   This is the "hardness" half of Theorem C.1, including its restriction "even when restricted to instances where $D$ is a DAG and every arc lies on a path of $\mathcal P_{\mathcal F}$". The paper proves it by a reduction from $\exists\forall$-DNF satisfiability ($\Sigma_2$-SAT): variable gadgets for the $x$- and $y$-variables, a term gadget per term, and forbidden pairs linking literal arcs to term arcs, after preprocessing the formula with two extra $x$- and two extra $y$-variables.
--
--   **Formalization Note** `Sigma2HardOn enc Restr Yes` states: for every alphabet and every $\Sigma^p_2$ language $L$ there is $f$ with $x\mapsto \mathrm{enc}(f\,x)$ polynomial-time computable, such that for every $x$, $\mathrm{Restr}(f\,x)$ holds and $x\in L \iff \mathrm{Yes}(f\,x)$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, Theorem C.1 and its proof, pp. 21-22 (PDF 22-23)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

theorem theorem_C_1_hard :
    Sigma2HardOn FPInst.enc
      (fun I : FPInst => I.G.toDigraph.IsDAG ∧
        ∀ e, ∃ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P ∧ e ∈ P)
      (fun I : FPInst =>
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          ∀ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P → (S ∩ P).Nonempty) := by sorry

end IdentifyControl
