-- Prove2me | Theorems.hex_5d.hex_7d.Thm_DirectedGlobalMincut_Sampling_feasible_flow_without_domination
-- name    : DirectedGlobalMincut.Sampling.feasible_flow_without_domination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:40.531702+00:00
-- url     : https://prove2.me/theorems/5d7dafc2-0e3d-59d9-8e13-94156537217c
-- title:
--   Converse of Claim 4.2 fails: $H_T$ can be feasible although $q$ dominates no point of $\mathcal A_r$
-- statement:
--   The converse of Claim 4.2 fails: feasibility of $H_T$ does not imply domination.
--
--   Claim 4.2 states that if $q\ge0$ dominates a point of the arborescence polytope $\mathcal A_r$, then $H_T$ with capacities $q$ carries a feasible flow routing the demand $d$. The converse is false. There exist a digraph $G$ on four vertices with eight arcs, a spanning $r$-arborescence $T$, and capacities $q\ge0$ such that
--
--   1. $q$ dominates no point of $\mathcal A_r$, and
--   2. $H_T$ with capacities $q$ still carries a feasible flow routing $d$.
--
--   The graph is the one of Figure 2: $T=\{r\to v_1,\ r\to v_2,\ v_1\to v_3\}$, plus both orientations of all pairs in $S=\{v_1,v_2,v_3\}$. Take $q=0$ on the two root arcs and $q=\frac12$ on the six arcs inside $S$. Every arborescence enters $S$ through a root arc, so every $x\in\mathcal A_r$ has $x(\delta^-(S))=1>0=q(\delta^-(S))$. The flow of Figure 2 uses only the arcs inside $S$, each with value $\frac12$.
--
--   Thus the hypothesis of Claim 4.2 is genuinely stronger than feasibility of the network. The domination assumption is needed elsewhere, namely for Lemma 3.1(a), and cannot be read off from a feasible flow.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, p. 7: 'Next we show the existence of the flow g_0 routing the demand d on H_T. This is the only step in which we require q to dominate some point x in A_r' and Claim 4.2 (Feasibility); converse of Claim 4.2, using the graph of Figure 2; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem feasible_flow_without_domination :
    ∃ (G : Graph 4 8) (T : Finset (Fin 8)) (q : Fin 8 → ℝ)
      (g : WarmNode (0 : Fin 4) T × WarmNode (0 : Fin 4) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧ (∀ e, 0 ≤ q e) ∧ ¬ Dominates G 0 q ∧
      FeasibleFlow (warmNetwork G 0 T q) g := by sorry

end DirectedGlobalMincut.Sampling
