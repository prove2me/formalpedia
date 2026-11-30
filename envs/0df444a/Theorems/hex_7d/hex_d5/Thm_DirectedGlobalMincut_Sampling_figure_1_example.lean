-- Prove2me | Theorems.hex_7d.hex_d5.Thm_DirectedGlobalMincut_Sampling_figure_1_example
-- name    : DirectedGlobalMincut.Sampling.figure_1_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:40.902865+00:00
-- url     : https://prove2.me/theorems/7dd55d52-c00b-4d30-a041-bbd540a0fefc
-- title:
--   Figure 1: $H_T$ for a graph with rooted connectivity 2 carries a feasible flow with $h\equiv 1/2$
-- statement:
--   Figure 1: the flow network $H_T$ of a graph with rooted connectivity $2$.
--
--   There exist a digraph $G$ on five vertices $r=0,a,b,c,d$ with eight arcs and a spanning $r$-arborescence $T$ of $G$ with the following properties.
--
--   1. With unit capacities, the minimum rooted cut value is exactly $2$: every nonempty $S\subseteq V\setminus\{r\}$ is entered by at least two arcs, and some $S$ by exactly two.
--   2. With capacities $q\equiv\frac12$ on the arcs $a_e=(s_{\mathrm{head}(e)},y_e)$, the network $H_T$ of Section 4.1 carries a feasible flow $g$ routing the demand $d$ whose projection is
--   $$h=g|_E\equiv\tfrac12 .$$
--
--   The graph is the one drawn in Figure 1 of the source. The tree is $T=\{f_1=r\to a,\ f_2=c\to b,\ f_3=r\to c,\ f_4=c\to d\}$. The non-tree arcs are $e_1=a\to b$, $e_2=a\to d$, $e_3=c\to a$ and $e_4=a\to c$.
--
--   The figure illustrates the construction of $H_T$. The capacities $q$ spread the unit in-degree of every vertex evenly over its two entering arcs, and the infinite-capacity auxiliary arcs reroute this flow to the tree-edge sinks.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Figure 1, p. 5 ('Illustration of the flow network H_T'; G and its r-arborescence T, unit capacities, r-mincut value 2, q(g) = 1/2) and Section 4.1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
namespace DirectedGlobalMincut.Sampling

theorem figure_1_example :
    ∃ (G : Graph 5 8) (T : Finset (Fin 8))
      (g : WarmNode (0 : Fin 5) T × WarmNode (0 : Fin 5) T → ℝ),
      AllArcs G ∧ IsTree G 0 T ∧
      (∀ S, IsRootedCut 0 S → 2 ≤ cutWeight G (fun _ => 1) S) ∧
      (∃ S, IsRootedCut 0 S ∧ cutWeight G (fun _ => 1) S = 2) ∧
      FeasibleFlow (warmNetwork G 0 T (fun _ => 1 / 2)) g ∧
      warmProjection G 0 T g = fun _ => 1 / 2 := by sorry

end DirectedGlobalMincut.Sampling
