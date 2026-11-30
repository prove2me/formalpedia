-- Prove2me | Theorems.hex_59.hex_04.Thm_AgnosticTNS_Aux_LB_leafBranching_succ_le_maxDegree
-- name    : AgnosticTNS.Aux.LB.leafBranching_succ_le_maxDegree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:33:27.807737+00:00
-- url     : https://prove2.me/theorems/59044cbf-7b63-40dd-ba5c-8235769dda07
-- title:
--   Leaf branching of a tree is at most $\Delta-1$
-- statement:
--   Let $T=([n],E)$ be a tree on $n\ge 3$ vertices with maximum degree $\Delta=\Delta(T)$. Root $T$ at a leaf $\ell$; the children of a vertex $v$ are its neighbours $u$ with $\mathrm{dist}(\ell,u)=\mathrm{dist}(\ell,v)+1$. Let $b$ be the least, over all leaves $\ell$, of the maximum number of children of a vertex. Then
--
--   $$
--   b \le \Delta - 1 .
--   $$
--
--   This is the remark in Corollary 5.1 that the branching parameter $b$ of the tree learner is controlled by the maximum degree, so that for bounded-degree trees the copy complexity exponent $2(1+b\,p_T)$ is bounded.
--
--   **Formalization Note** $b$ is the published `leafBranching T` (minimum over leaves of degree one); the statement is $b+1\le\Delta$ in natural numbers.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.1, p.39: 'For n ≥ 3, b ≤ Δ − 1'

import Mathlib
import Definitions.hex_22.hex_7a.Def_AgnosticTNS_leafBranching
open Classical

namespace AgnosticTNS.Aux.LB

theorem leafBranching_succ_le_maxDegree (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hT : T.IsTree) : leafBranching T + 1 ≤ T.maxDegree := by sorry

end AgnosticTNS.Aux.LB
