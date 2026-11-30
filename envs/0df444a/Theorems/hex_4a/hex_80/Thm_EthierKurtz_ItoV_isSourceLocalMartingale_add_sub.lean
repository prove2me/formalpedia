-- Prove2me | Theorems.hex_4a.hex_80.Thm_EthierKurtz_ItoV_isSourceLocalMartingale_add_sub
-- name    : EthierKurtz.ItoV.isSourceLocalMartingale_add_sub
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:46.832114+00:00
-- url     : https://prove2.me/theorems/4a804eb3-738d-41ca-bba2-cbc3f08d755a
-- title:
--   Sums and differences of continuous local martingales are local martingales
-- statement:
--   Let $(\mathcal F_t)_{t\ge 0}$ be a filtration on a finite measure space and let $M$ and $M'$ be real processes with continuous paths that are local martingales in the sense of Ethier and Kurtz: each admits stopping times increasing to $\infty$ almost surely along which the stopped processes are martingales. Then
--
--   1. $M+M'$ is a local martingale in the same sense, and
--   2. $M-M'$ is a local martingale in the same sense.
--
--   This closure property is what makes polarization available for continuous local martingales, for instance
--
--   $$
--   \langle M_i,M_j\rangle=\tfrac14\big(\langle M_i+M_j\rangle-\langle M_i-M_j\rangle\big),
--   $$
--
--   which is how the quadratic covariations of the coordinates of the martingale part enter the change of variables formula.
--
--   **Formalization Note** Both processes and their combinations are stated with `EthierKurtz.IsSourceLocalMartingale`; no right-continuity of the filtration is assumed.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5); standard closure property of continuous local martingales (cf. Revuz & Yor, 3rd ed., Ch. IV, Sec. 1).

import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.isSourceLocalMartingale_add_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (M M' : ℝ≥0 → Ω → ℝ) (hMc : ∀ ω, Continuous (fun t => M t ω))
    (hM'c : ∀ ω, Continuous (fun t => M' t ω))
    (hM : EthierKurtz.IsSourceLocalMartingale P ℱ M)
    (hM' : EthierKurtz.IsSourceLocalMartingale P ℱ M') :
    EthierKurtz.IsSourceLocalMartingale P ℱ (fun t ω => M t ω + M' t ω) ∧
      EthierKurtz.IsSourceLocalMartingale P ℱ (fun t ω => M t ω - M' t ω) := by sorry
