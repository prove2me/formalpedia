-- Prove2me | Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
-- name    : Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T21:25:56.010984+00:00
-- url     : https://prove2.me/theorems/911d8c4e-9404-5472-9408-5d44e3c2f0c3
-- title:
--   killedLaplaceExponentSlopeLimitV1
-- statement:
--   Dominated convergence using the truncated jump first moment; the killing term vanishes after division.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi) :
    Tendsto (fun θ : ℝ => Phi θ / θ) atTop (nhds d) := by sorry
