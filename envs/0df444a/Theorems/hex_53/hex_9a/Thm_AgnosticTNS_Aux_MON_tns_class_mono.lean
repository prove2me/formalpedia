-- Prove2me | Theorems.hex_53.hex_9a.Thm_AgnosticTNS_Aux_MON_tns_class_mono
-- name    : AgnosticTNS.Aux.MON.tns_class_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:50:45.816275+00:00
-- url     : https://prove2.me/theorems/539a28a8-830c-5625-9a6a-e2f65ba80a94
-- title:
--   TNS classes grow with the graph; open MPS $\subseteq$ periodic MPS (Remark 5.3)
-- statement:
--   This is the class inclusion used in Remark 5.3 of Caro–McHugh–Strelchuk (comparison on paths): every open-boundary MPS admits a periodic-boundary representation with the same bond bound.
--
--   Let $d\ge0$ and $\chi\ge1$. Then:
--
--   1. For graphs $G=([n],E)\subseteq G'=([n],E')$ on the same vertex set (every edge of $G$ is an edge of $G'$),
--   $$
--   S_d(G,\chi)\subseteq S_d(G',\chi).
--   $$
--   2. In particular, for the path $P_n$ and the cycle $C_n$ on $[n]$ (for $n\le 2$ the cycle graph is the complete graph on $[n]$, which still contains $P_n$),
--   $$
--   S_d(P_n,\chi)\subseteq S_d(C_n,\chi).
--   $$
--
--   Each new edge carries a virtual index of dimension one, which leaves the contraction (2.2) unchanged. Consequently a guarantee proved against periodic-boundary MPSs of bond dimension at most $\chi$, such as that of [LCH25], implies the overlap guarantee for the open-boundary reference class $S_d(P_n,\chi)$ used by the paper.
--
--   **Formalization Note** $P_n$ and $C_n$ are Mathlib's `SimpleGraph.pathGraph n` and `SimpleGraph.cycleGraph n`; $S_d(G,\chi)$ is `AgnosticTNS.TNSchi`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.3 (Comparison on paths), p.40; Definition 2.1, Eqs. (2.2)-(2.3), p.12

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
open AgnosticTNS

namespace AgnosticTNS.Aux.MON

theorem tns_class_mono (d χ : ℕ) (hχ : 1 ≤ χ) :
    (∀ (n : ℕ) (G G' : SimpleGraph (Fin n)), G ≤ G' → TNSchi d G χ ⊆ TNSchi d G' χ) ∧
    (∀ n : ℕ, TNSchi d (SimpleGraph.pathGraph n) χ ⊆ TNSchi d (SimpleGraph.cycleGraph n) χ) := by sorry

end AgnosticTNS.Aux.MON
