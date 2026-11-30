-- Prove2me | Theorems.hex_52.hex_c2.Thm_MetricTSPSublinear_scale_homogeneous
-- name    : MetricTSPSublinear.scale_homogeneous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:06:35.711146+00:00
-- url     : https://prove2.me/theorems/52c27795-6f6c-5fff-acc2-d415cfe5bc13
-- title:
--   Homogeneity: $M,K,\mathrm{TSP}$ scale linearly with the metric
-- statement:
--   Positive homogeneity of the three quantities compared in Claims 3.2–3.3 of Azarmehr–Behnezhad. Multiplying all distances by $\lambda\ge0$ multiplies the MST weight $M$, the Cut LP value $K(S)$ and the optimal tour length $\mathrm{TSP}$ by $\lambda$. This justifies normalizing the scale of the metric, for instance assuming the minimum or maximum distance is $1$, as is customary when distances are rounded or bucketed (Section 9). It also shows that all approximation ratios in the paper are scale invariant.
--
--   **Setting.** Let $d$ be a real cost function on $V=\{0,\dots,n-1\}$, let $\lambda\ge0$, let $S\subseteq V$, and write $\lambda d$ for the function $(u,v)\mapsto\lambda\,d(u,v)$.
--
--   **Claim.**
--   $$M(\lambda d)=\lambda M(d),\qquad K_{\lambda d}(S)=\lambda K_d(S),\qquad \mathrm{TSP}(\lambda d)=\lambda\,\mathrm{TSP}(d).$$
--
--   **Formalization Note.** No metric or nonnegativity assumption is needed. Each quantity is an infimum over a fixed family (spanning trees, feasible cut vectors, tours) of a linear function of $d$, and $\inf(\lambda A)=\lambda\inf A$ for $\lambda\ge0$ holds for every set $A\subseteq\mathbb R$ under Lean's conventions for $\inf$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3) and distance normalization (Section 9)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem scale_homogeneous {n : ℕ} (d : Fin n → Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (S : Finset (Fin n)) :
    DoublingMST.mstWeight (fun u v => lam * d u v) = lam * DoublingMST.mstWeight d ∧
      cutLP (fun u v => lam * d u v) S = lam * cutLP d S ∧
      MetricTSP.tspOpt (fun u v => lam * d u v) = lam * MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
