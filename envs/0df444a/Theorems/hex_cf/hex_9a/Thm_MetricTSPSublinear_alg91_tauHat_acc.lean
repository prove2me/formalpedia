-- Prove2me | Theorems.hex_cf.hex_9a.Thm_MetricTSPSublinear_alg91_tauHat_acc
-- name    : MetricTSPSublinear.alg91_tauHat_acc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:09:04.969581+00:00
-- url     : https://prove2.me/theorems/cf9a8f28-306e-45d7-9a39-806870a5d91c
-- title:
--   Lemma 9.1 analysis: the matching-based estimate $\widehat\tau$ is accurate
-- statement:
--   For the algorithm of Lemma 9.1 with parameters satisfying `Par.Ok`, a metric $d$ with $M\le\widehat M$, $n\ge n_0$, an implementation satisfying the laws `Lawful2` (bipartite conflict graph of bounded size, potential conflicts equal to neighbourhoods), good base samples and a run stage, the estimate $\widehat\tau$ of the conflict-cover cost $\tau$ (peeling with random pivots, random greedy maximal matching, vertex sampling) satisfies
--   $$\Pr\bigl[\,\neg(\tau/2-\varepsilon\widehat M\le\widehat\tau\le\tau)\,\bigr]\le\tfrac1{24}$$
--   over the estimation randomness.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §9.2.2, Claims 9.6–9.11, pp.38–42.

import Mathlib
import Definitions.hex_6e.hex_1d.Def_MetricTSPSublinear_alg91
import Definitions.hex_ea.hex_29.Def_MetricTSPSublinear_alg91b

open scoped Classical

namespace MetricTSPSublinear

open MTSPS9 in
theorem alg91_tauHat_acc {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful2 Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ tauHat P d Mhat im St ωc ωe.2 ∧ tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 := by sorry

end MetricTSPSublinear
