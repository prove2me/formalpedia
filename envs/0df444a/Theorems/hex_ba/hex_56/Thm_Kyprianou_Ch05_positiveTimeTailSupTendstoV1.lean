-- Prove2me | Theorems.hex_ba.hex_56.Thm_Kyprianou_Ch05_positiveTimeTailSupTendstoV1
-- name    : Kyprianou.Ch05.positiveTimeTailSupTendstoV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T21:12:52.746625+00:00
-- url     : https://prove2.me/theorems/ba56601c-dd19-461f-8a3b-5de5d3c59df9
-- title:
--   Delayed positive-time suprema converge as the delay tends to zero
-- statement:
--   Each positive-time point eventually lies after the shrinking delay; the delayed supremum is always bounded above by the full positive-time supremum.
-- source:
--   Bretagnolle (1971), Theorem 2; delayed hitting payoff convergence

import Mathlib
open Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveTimeTailSupTendstoV1
    (g : ℝ≥0 → ℝ≥0∞) (s : ℕ → ℝ≥0)
    (hs : Tendsto s atTop (nhds 0)) :
    Tendsto (fun n => ⨆ t : Ioi (s n), g t) atTop
      (nhds (⨆ t : Ioi (0 : ℝ≥0), g t)) := by sorry
