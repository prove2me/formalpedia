-- Prove2me | Theorems.hex_d4.hex_0f.Thm_BatchMaxService_Metric_phaseRun_polyWork
-- name    : BatchMaxService.Metric.phaseRun_polyWork
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:41.256893+00:00
-- url     : https://prove2.me/theorems/d40f027b-0c7f-5f3c-880b-94f191c3a87b
-- title:
--   Polynomial charged work of the phase controller
-- statement:
--   Let $\rho$ be real and let $f$ be a family of tree procedures (one for every finite metric on $N$ sites) whose charged work on every nonempty terminal set is at most $C_0(N+1)^{d_0}$. Then there are constants $C,d$ such that for every $N$, every metric on $N$ sites and every input with $Q$ requests, the total charged work of the phase algorithm is at most
--   $$C\,(Q+1)^d\,(N+1)^d .$$
--
--   This is the running-time part of Proposition 5.6: there are at most $Q$ epochs and phases, and maintaining the maximum and traversing the trees adds polynomial work.
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Proposition 5.6 and its proof (printed p. 18)

import Mathlib
import Definitions.hex_3a.hex_2e.Def_BatchMaxService_Metric_PhaseAlgorithm

namespace BatchMaxService.Metric

/-- Uniform polynomial charged work of the phase controller, given a polynomial tree procedure. -/
theorem phaseRun_polyWork (ρ : ℝ) (f : ∀ n, MetricSpace (Fin n) → TreeProcedure n)
    (hf : PolynomialTreeWork f) : PolynomialPhaseWork ρ f := by sorry

end BatchMaxService.Metric
