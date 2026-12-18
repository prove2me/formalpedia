-- Prove2me | Theorems.hex_4f.hex_72.Thm_IdentifyControl_theorem_C_2_hard
-- name    : IdentifyControl.theorem_C_2_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:58.184484+00:00
-- url     : https://prove2.me/theorems/4f7295a4-66a9-59c9-878c-2d9571d3a34f
-- title:
--   Identification with forbidden pairs is $\Sigma^p_2$-hard under the restrictions of Theorem C.2
-- statement:
--   **Hardness part of Theorem C.2, restricted version.** Every language in $\Sigma^p_2$ reduces in polynomial time to the identification problem with forbidden pairs. Moreover, the reduction can be chosen so that every output instance $(D,s,t,\mathcal F,\bar E,k)$ satisfies:
--
--   1. $D$ is a directed acyclic graph;
--   2. every arc $e\in E$ lies on a path $P\in\mathcal P_{\mathcal F}$;
--   3. $F\cap\bar E\neq\emptyset$ for each $F\in\mathcal F$.
--
--   Here the instance is a yes-instance when $D$ is acyclic and some $S\subseteq E$ with $|S|\le k$ makes $S\cup\bar E$ identifying for $\{\mathbb 1_P: P\in\mathcal P_{\mathcal F}\}$.
--
--   The paper proves this by reducing from the restricted Forbidden Pairs Path Interdiction problem of Theorem C.1. It takes three copies of the digraph: copies $0$ and $1$ run in parallel from $s$ to the start of copy $2$, $\bar E$ is copy $2$, and forbidden pairs link copies $0$/$1$ to copy $2$.
--
--   **Formalization Note** `Sigma2HardOn enc Restr Yes` states: for every $\Sigma^p_2$ language $L$ there is $f$ with $x\mapsto\mathrm{enc}(f\,x)$ polynomial-time computable, $\mathrm{Restr}(f\,x)$ for all $x$, and $x\in L\iff \mathrm{Yes}(f\,x)$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, Theorem C.2 and its proof, pp. 22-24 (PDF 23-25)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

namespace IdentifyControl

theorem theorem_C_2_hard :
    Sigma2HardOn FPIdInst.enc
      (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
        (∀ e, ∃ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P ∧ e ∈ P) ∧
        ∀ f ∈ I.pairs, (f ∩ I.Ebar).Nonempty)
      (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
        ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
          IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar)) := by sorry

end IdentifyControl
