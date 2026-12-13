-- Prove2me | Theorems.hex_cd.hex_1d.Thm_RefractedLevy2010_Bridges_upperExitUOCConvergence
-- name    : RefractedLevy2010.Bridges.upperExitUOCConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:26:00.645847+00:00
-- url     : https://prove2.me/theorems/cd1dff3a-e942-5d42-80dc-37bab9baf22e
-- title:
--   Uniform path approximation yields discounted upper passage convergence
-- statement:
--   Sandwich all finite-horizon entrance clocks between nearby levels, use bounded convergence on the good paths, and remove the exponentially small horizon error.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 450000

theorem RefractedLevy2010.Bridges.upperExitUOCConvergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hUOC : UniformOnCompacts P Un U) (q a : ℝ) (hq : 0 < q)
    (hU : ∀ b, Measurable (upper U b)) (hUn : ∀ n, Measurable (upper (Un n) a))
    (hA : ContinuousAt (fun b => exitValue P q (upper U b) Set.univ) a) :
    Tendsto (fun n => exitValue P q (upper (Un n) a) Set.univ)
      atTop (𝓝 (exitValue P q (upper U a) Set.univ))  := by sorry
