-- Prove2me | Theorems.hex_7b.hex_cd.Thm_MetricTSPSublinear_alg91e_Ahat_acc
-- name    : MetricTSPSublinear.alg91e_Ahat_acc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:49:37.070914+00:00
-- url     : https://prove2.me/theorems/7bcd3e8f-97f4-4a72-89f9-b1d22d778fe0
-- title:
--   Lemma 9.1 analysis: the importance-sampling estimate $\widehat A$ is accurate (explicit edge code)
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ with $M\le\widehat M$, $n\ge n_0$, a lawful implementation, good base samples and a run stage, the importance-sampling estimate $\widehat A$ of the total contracted-cell weight $A$ (sampling vertices with coin-discretized probabilities proportional to $d(v,S_{\mathrm{root}})$) satisfies
--   $$\Pr\bigl[\,|\widehat A-A|>\varepsilon\widehat M\,\bigr]\le\tfrac1{24}$$
--   over the estimation randomness.
--
--   This is the version for the definitions `MetricTSPSublinear_alg91e`/`alg91be`, which break ties by the explicit edge code $\min(u,v)n+\max(u,v)$.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9.2.1, Claim 9.5, p.37.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
theorem alg91e_Ahat_acc {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ |AhatAlg P d Mhat im St ωc ωe.1 - im.A St ωc| ≤ P.ε * Mhat) ≤ 1 / 24 := by sorry

end MetricTSPSublinear
