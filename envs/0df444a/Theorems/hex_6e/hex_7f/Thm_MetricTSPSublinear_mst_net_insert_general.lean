-- Prove2me | Theorems.hex_6e.hex_7f.Thm_MetricTSPSublinear_mst_net_insert_general
-- name    : MetricTSPSublinear.mst_net_insert_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:36.44626+00:00
-- url     : https://prove2.me/theorems/6e7f79e6-52a4-5a46-85e8-9f91971137b8
-- title:
--   MST extension from an arbitrary net
-- statement:
--   MST extension from a net, with no injectivity assumption. Let $S$ be a set of representatives, listed by an arbitrary map $\iota$ (repetitions allowed), and assign each point outside $S$ to a representative $\iota(\rho(v))$. Then $M(V)\le M(S)+\sum_{v\notin S}d(v,\iota(\rho(v)))$. This is the MST counterpart of `tsp_net_insert_le` (the TSP version, which carries a factor $2$). It generalizes `mst_net_insert_le` by dropping the requirement that $\iota$ be injective. It is the accounting used when points are charged to representatives or cluster centres in the MST estimates of Azarmehr–Behnezhad (Sections 5 and 8; cf. Claim 3.2).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, let $m\ge1$, and let $\iota:\{0,\dots,m-1\}\to V$ and $\rho:V\to\{0,\dots,m-1\}$ be arbitrary maps. Write $d_\iota(i,j)=d(\iota(i),\iota(j))$ for the induced instance on the representatives and $M(\cdot)$ for MST weight.
--
--   **Claim.**
--   $$M(d)\;\le\;M(d_\iota)+\sum_{v\notin\iota(\{0,\dots,m-1\})}d\bigl(v,\iota(\rho(v))\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, charging to representatives in MST estimates (Sections 5, 8); cf. Claim 3.2

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_net_insert_general {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (ρ : Fin n → Fin m) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι i) (ι j)) +
      ∑ v ∈ Finset.univ.filter (fun v => v ∉ Set.range ι), d v (ι (ρ v)) := by
  sorry

end MetricTSPSublinear
