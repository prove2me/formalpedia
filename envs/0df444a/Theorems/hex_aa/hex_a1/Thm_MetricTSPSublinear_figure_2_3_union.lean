-- Prove2me | Theorems.hex_aa.hex_a1.Thm_MetricTSPSublinear_figure_2_3_union
-- name    : MetricTSPSublinear.figure_2_3_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:59.993669+00:00
-- url     : https://prove2.me/theorems/aaa1af5a-363d-5ab2-ba19-5840f3f305d7
-- title:
--   Figure 2.3: two dominated subtrees sharing a root need not form a dominated union
-- statement:
--   The phenomenon of Figure 2.3 in the overview of Azarmehr–Behnezhad (Section 2.2.3): "Let $T_1$ and $T_2$ be two subtrees sharing a root $r$ and otherwise disjoint. Suppose that each subtree has been shortened such that it is dominated by the metric ... Observe that, while each tree is dominated individually, the same need not be true about $T_1\cup T_2$. That is, there may exist vertices $u\in T_1$ and $v\in T_2$ such that $d_{T_\cup}(u,v)>d(u,v)$. Indeed, although we are guaranteed that $d_{T_\cup}(u,v)=d_{T_1}(u,r)+d_{T_2}(r,v)\le d(u,r)+d(r,v)$, still $d(u,v)$ may be significantly smaller than $d(u,r)+d(r,v)$."
--
--   **Instance.** Take three points $r=0$, $u=1$, $v=2$ with the uniform metric $d(a,b)=1$ for $a\ne b$. Let $T_1=\{ru\}$ and $T_2=\{rv\}$, with unit edge weights.
--
--   **Claim.**
--
--   1. $d$ is a metric.
--   2. $T_1$ is dominated on its vertices $\{r,u\}$, and $T_2$ is dominated on $\{r,v\}$.
--   3. $d_{T_1\cup T_2}(u,v)=d_{T_1}(u,r)+d_{T_2}(r,v)$.
--   4. $d(u,v)=1<2=d_{T_1\cup T_2}(u,v)$, so the union is not dominated.
--
--   This is why the paper further shortens the combined subtrees through a vertex cover of the conflict graph.
--
--   **Formalization Note** Tree distances use `treeDist`, the sum over the edges separating the two endpoints. Vertices are elements of `Fin 3`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.3 and Figure 2.3 (pp.7-8)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist

namespace MetricTSPSublinear

theorem figure_2_3_union :
    DoublingMST.IsMetric (fun a b : Fin 3 => if a = b then (0 : ℝ) else 1) ∧
    (∀ a ∈ ({0, 1} : Finset (Fin 3)), ∀ b ∈ ({0, 1} : Finset (Fin 3)),
      treeDist {s((0 : Fin 3), 1)} (fun _ => (1 : ℝ)) a b ≤ if a = b then 0 else 1) ∧
    (∀ a ∈ ({0, 2} : Finset (Fin 3)), ∀ b ∈ ({0, 2} : Finset (Fin 3)),
      treeDist {s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) a b ≤ if a = b then 0 else 1) ∧
    treeDist {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 1 2 =
      treeDist {s((0 : Fin 3), 1)} (fun _ => (1 : ℝ)) 1 0 + treeDist {s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 0 2 ∧
    (if (1 : Fin 3) = 2 then (0 : ℝ) else 1) < treeDist {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} (fun _ => (1 : ℝ)) 1 2 := by
  sorry

end MetricTSPSublinear
