-- Prove2me | Theorems.hex_5c.hex_a4.Thm_IdentifyControl_theorem_C_2_mem
-- name    : IdentifyControl.theorem_C_2_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:22:05.058305+00:00
-- url     : https://prove2.me/theorems/5ca47938-44a4-5093-9678-d7ad11aef3e6
-- title:
--   Identification with forbidden pairs is in $\Sigma^p_2$
-- statement:
--   **Membership part of Theorem C.2.** The identification problem with forbidden pairs lies in $\Sigma^p_2$.
--
--   An instance is a directed acyclic graph $D=(V,E)$, nodes $s,t$, a family $\mathcal F\subseteq\binom E2$, a set $\bar E\subseteq E$ and $k\in\mathbb N$. Let $X=\{\mathbb 1_P : P\in\mathcal P_{\mathcal F}\}$, where $\mathcal P_{\mathcal F}$ is the set of $s$-$t$-paths containing no $F\in\mathcal F$. The instance is a yes-instance when
--   $$
--   \exists S\subseteq E,\ |S|\le k:\quad S\cup\bar E \text{ is identifying for } X ,
--   $$
--   i.e. any two distinct $P,Q\in\mathcal P_{\mathcal F}$ differ on an arc of $S\cup\bar E$. The language of codes of yes-instances belongs to $\Sigma^p_2$.
--
--   This is the membership half of the $\Sigma^p_2$-completeness statement of Theorem C.2.
--
--   **Formalization Note** The input is required to be a DAG, so the yes-language consists of codes of acyclic instances with a solution; acyclicity is part of the condition being decided. Instances are `FPIdInst`, coded by `FPIdInst.enc`; $\Sigma^p_2$ is `BudgetCoreExchange.Sigma2P` over `Sym`.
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

theorem theorem_C_2_mem :
    yesLang FPIdInst.enc (fun I : FPIdInst => I.G.toDigraph.IsDAG ∧
      ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
        IsIdentifying (I.G.toDigraph.XvalidPath I.s I.t I.pairs) (S ∪ I.Ebar)) ∈
      BudgetCoreExchange.Sigma2P Sym := by sorry

end IdentifyControl
