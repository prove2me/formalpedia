-- Prove2me | Theorems.hex_70.hex_72.Thm_BatchMaxService_Metric_phaseRun_deterministic
-- name    : BatchMaxService.Metric.phaseRun_deterministic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:41.186275+00:00
-- url     : https://prove2.me/theorems/7072ff38-106c-529b-b618-fdc21ad4e784
-- title:
--   The phase controller is causal
-- statement:
--   For every waiting divisor $\rho>0$ and every deterministic tree procedure, the phase algorithm (Algorithm 4 with a general tree procedure) is a deterministic online algorithm: if two inputs $I,J$ reveal the same requests (identities, arrival times and locations) up to time $t\ge0$ and start at the same site, then their service logs agree on all events with time at most $t$.
--
--   This is the determinism and nonanticipation part of Proposition 5.6 and Theorem 5.8.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Proposition 5.6 (printed p. 18), Theorem 5.8 (printed p. 18), Algorithm 4 (printed p. 19)

import Mathlib
import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm

namespace BatchMaxService.Metric

/-- The phase controller is causal: its log through time `t` depends only on the
    requests revealed by time `t`. -/
theorem phaseRun_deterministic {n : ℕ} [MetricSpace (Fin n)] (ρ : ℝ) (hρ : 0 < ρ)
    (f : TreeProcedure n) : DeterministicOnline (phaseRun ρ f) := by sorry

end BatchMaxService.Metric
