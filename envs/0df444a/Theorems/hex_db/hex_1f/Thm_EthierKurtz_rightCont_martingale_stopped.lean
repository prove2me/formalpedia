-- Prove2me | Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
-- name    : EthierKurtz.rightCont_martingale_stopped
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:44:00.132097+00:00
-- url     : https://prove2.me/theorems/db1f6c5a-c0c7-5b52-94f6-2da5f5d439a0
-- title:
--   Optional stopping for right-continuous martingales
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$ indexed by $[0,\infty)$. This filtration is not assumed right-continuous or complete. Let $N=(N_t)_{t\ge0}$ be a real-valued $(\mathcal F_t)$-martingale all of whose paths $t\mapsto N_t(\omega)$ are right-continuous, and let $\tau$ be an $(\mathcal F_t)$-stopping time with values in $[0,\infty]$. Then the stopped process
--
--   $$N^\tau_t=N_{t\wedge\tau},\qquad t\ge0,$$
--
--   is again an $(\mathcal F_t)$-martingale.
--
--   This is the continuous-time optional stopping theorem. It is the basic tool for localizing martingale problems at exit times and at the stopping times of a localizing sequence.
--
--   **Formalization Note** The stopped process is Mathlib's `stoppedProcess N τ`, with $\tau:\Omega\to[0,\infty]$ encoded as `WithTop ℝ≥0`. Right-continuity is required for every path, not just almost surely.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 2, Section 2, Theorem 2.13 (optional sampling theorem) and its consequence that X(·∧τ) is a martingale

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- Optional stopping in continuous time: a real martingale with right-continuous paths,
stopped at a stopping time, is again a martingale. -/
theorem rightCont_martingale_stopped {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (N : ℝ≥0 → Ω → ℝ) (hN : Martingale N ℱ P)
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess N τ) ℱ P := by sorry
