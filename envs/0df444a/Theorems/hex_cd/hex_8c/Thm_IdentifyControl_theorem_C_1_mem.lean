-- Prove2me | Theorems.hex_cd.hex_8c.Thm_IdentifyControl_theorem_C_1_mem
-- name    : IdentifyControl.theorem_C_1_mem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:08.568827+00:00
-- url     : https://prove2.me/theorems/cd8c4d93-b8d2-562f-8c6c-5decc77adb03
-- title:
--   Forbidden Pairs Path Interdiction is in $\Sigma^p_2$
-- statement:
--   **Membership part of Theorem C.1.** Forbidden Pairs $s$-$t$-Path Interdiction lies in $\Sigma^p_2$.
--
--   An instance is a digraph $D=(V,E)$, nodes $s,t\in V$, a family $\mathcal F$ of two-element arc sets, and $k\in\mathbb N$. Let $\mathcal P_{\mathcal F}$ be the set of $s$-$t$-paths $P$ that contain no $F\in\mathcal F$ completely. The instance is a yes-instance when
--   $$
--   \exists S\subseteq E,\ |S|\le k:\quad \forall P\in\mathcal P_{\mathcal F}:\ P\cap S\neq\emptyset .
--   $$
--   The language of codes of yes-instances belongs to $\Sigma^p_2$.
--
--   This is the "membership" half of the $\Sigma^p_2$-completeness statement of Theorem C.1. The paper notes that membership is clear from the $\exists\forall$ form of the problem: the guessed set $S$ and the universally quantified path $P$ both have polynomial size, and the inner condition is checkable in polynomial time.
--
--   **Formalization Note** Instances are `FPInst` (pairs given as a list of pairs of distinct arc indices, $k$ in binary), coded by `FPInst.enc`. $\Sigma^p_2$ is the published `BudgetCoreExchange.Sigma2P` over the code alphabet `Sym`.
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

theorem theorem_C_1_mem :
    yesLang FPInst.enc (fun I : FPInst =>
      ∃ S : Finset (Fin I.G.arcs.length), S.card ≤ I.k ∧
        ∀ P, I.G.toDigraph.IsValidPath I.s I.t I.pairs P → (S ∩ P).Nonempty) ∈
      BudgetCoreExchange.Sigma2P Sym := by sorry

end IdentifyControl
