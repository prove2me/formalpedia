-- Prove2me | Theorems.hex_7c.hex_40.Thm_MetricTSPSublinear_alg91e_base_bad_small
-- name    : MetricTSPSublinear.alg91e_base_bad_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:49:35.195515+00:00
-- url     : https://prove2.me/theorems/7c402a80-7515-4708-9498-3932df11aedf
-- title:
--   Lemma 9.1 analysis: the base samples are good with probability $\ge 11/12$ (explicit edge code)
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ and $n\ge n_0$, the base samples $(S_0,S_1,S_{\mathrm{split}})$ fail the event `BaseGood` with probability at most $1/12$:
--   $$\Pr[\neg\,\mathrm{BaseGood}]\le\tfrac1{12}.$$
--   `BaseGood` requires a nonempty root sample hitting every window of a short tour, short Prim explorations, small candidate degrees, small fragments and a small filter set $H_1$; candidate edges are tie-broken by the rooted-Kruskal key.
--
--   This is the version for the definitions `MetricTSPSublinear_alg91e`/`alg91be`, which break ties by the explicit edge code $\min(u,v)n+\max(u,v)$.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, Lemma 5.1 and §9.1, pp.15, 34–36.

import Mathlib
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9E in
theorem alg91e_base_bad_small {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) (hn : P.n0 ≤ n) :
    prob (fun ωb : ΩB P n => ¬ BaseGood P d ωb) ≤ 1 / 12 := by sorry

end MetricTSPSublinear
