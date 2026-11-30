-- Prove2me | Theorems.hex_59.hex_3a.Thm_MetricTSPSublinear_alg91e_valid_core
-- name    : MetricTSPSublinear.alg91e_valid_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:50:03.152977+00:00
-- url     : https://prove2.me/theorems/593a5973-0bdd-4507-b8cc-03c4b67faba9
-- title:
--   Lemma 9.1 analysis: the estimator target $L$ is a lower bound on $K$ (explicit edge code)
-- statement:
--   For every run stage of the algorithm of Lemma 9.1 and every value of the cell randomness, and for every lawful implementation of its local computations, the target value
--   $$L=\sum_{\text{regular }P}K_P+\sum_{\text{contracted }P}(A_P-\tau_P)$$
--   is at most the cut LP value $K$ of the metric. This is the validity half of the analysis: the local trees of the cells satisfy the cell constraints (9), contracted cells use fragment shortenings combined along a minimum half-integral cover of the conflict graph (Claim 7.1), and the glued dual solution is feasible (Claim 6.1), so weak duality applies.
--
--   This is the version for the definitions `MetricTSPSublinear_alg91e`/`alg91be`, which break ties by the explicit edge code $\min(u,v)n+\max(u,v)$.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §6–7, Claims 6.1 and 7.1, pp.21–24.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
theorem alg91e_valid_core {n : ℕ} {d : Fin n → Fin n → ℝ} {P : Par} (im : Impl P d) {Mhat : ℝ}
    (him : im.Lawful Mhat) (hd : DoublingMST.IsMetric d) (ωb : ΩB P n) (St : Stage n)
    (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    im.Lpap St ωc ≤ cutLP d Finset.univ := by sorry

end MetricTSPSublinear
