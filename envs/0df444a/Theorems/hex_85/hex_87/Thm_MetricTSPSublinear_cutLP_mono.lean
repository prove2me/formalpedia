-- Prove2me | Theorems.hex_85.hex_87.Thm_MetricTSPSublinear_cutLP_mono
-- name    : MetricTSPSublinear.cutLP_mono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:38:24.551876+00:00
-- url     : https://prove2.me/theorems/8587529e-d77e-59cb-821c-a9c745ff00f6
-- title:
--   $K(S)\le K(S')$ for $S\subseteq S'$ (monotonicity of the Cut LP)
-- statement:
--   Monotonicity of the Cut LP value in the terminal set, used throughout the terminal-refinement analysis of Azarmehr–Behnezhad. **Section 2.2.1** states: "It can be shown that $K(S)\le K$ for any vertex set $S\subseteq V$. Therefore, the process above stops within $1/\varepsilon$ iterations." **Corollary 5.4** proves the case $S'=V$.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$. For $S\subseteq V$, $K(S)$ is the optimal value of the Cut LP on the metric induced by $S$:
--   $$K(S)=\min\Bigl\{\sum_{\{u,v\}\subseteq S}d(u,v)\,x_{uv}\ :\ x(\delta_S(A))\ge1\ (\emptyset\ne A\subsetneq S),\ x\ge0\Bigr\}.$$
--
--   **Claim.** For all $S\subseteq S'\subseteq V$,
--   $$K(S)\le K(S') .$$
--
--   This generalizes Corollary 5.4 ($K(S)\le K(V)=K$). It is the fact behind statements such as "adding the $r$-net $N$ to $S$ can only increase $K(S)$", i.e. $K(S)\le K(S\cup N)\le K$, which bound the number of refinement rounds by $1/\varepsilon$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 'It can be shown that K(S) <= K for any vertex set S' (p.6) and Corollary 5.4 with proof via Lemmas 4.2, 5.3 (pp.16-17); generalization from V to any superset S'

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_mono {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S S' : Finset (Fin n)) (hSS : S ⊆ S') : cutLP d S ≤ cutLP d S' := by sorry

end MetricTSPSublinear
