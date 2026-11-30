-- Prove2me | Theorems.hex_5e.hex_7d.Thm_MetricTSPSublinear_alg91_base_bad_small
-- name    : MetricTSPSublinear.alg91_base_bad_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:08:57.55888+00:00
-- url     : https://prove2.me/theorems/5e7d9acc-c09d-43e9-93fb-a0b3afbcaa36
-- title:
--   Lemma 9.1 analysis: the base samples are good with probability $\ge 11/12$
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ and $n\ge n_0$, the base samples $(S_0,S_1,S_{\mathrm{split}})$ fail the event `BaseGood` with probability at most $1/12$:
--   $$\Pr[\neg\,\mathrm{BaseGood}]\le\tfrac1{12}.$$
--   `BaseGood` requires a nonempty root sample hitting every window of a short tour, short Prim explorations, small candidate degrees, small fragments and a small filter set $H_1$; candidate edges are tie-broken by the rooted-Kruskal key.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, Lemma 5.1 and §9.1, pp.15, 34–36.

import Mathlib
import Definitions.hex_6e.hex_1d.Def_MetricTSPSublinear_alg91
import Definitions.hex_ea.hex_29.Def_MetricTSPSublinear_alg91b

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9 in
theorem alg91_base_bad_small {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) (hn : P.n0 ≤ n) :
    prob (fun ωb : ΩB P n => ¬ BaseGood P d ωb) ≤ 1 / 12 := by sorry

end MetricTSPSublinear
