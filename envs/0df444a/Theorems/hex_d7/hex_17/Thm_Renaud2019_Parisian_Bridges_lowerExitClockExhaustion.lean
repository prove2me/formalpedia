-- Prove2me | Theorems.hex_d7.hex_17.Thm_Renaud2019_Parisian_Bridges_lowerExitClockExhaustion
-- name    : Renaud2019.Parisian.Bridges.lowerExitClockExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:42.32745+00:00
-- url     : https://prove2.me/theorems/d717fcb8-bd01-53c5-855a-12d791edc05f
-- title:
--   Receding lower exit clocks exhaust finite time
-- statement:
--   A càdlàg path is bounded below on every extended compact initial interval, so a sufficiently low barrier cannot have been reached by that time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Theorems.hex_3d.hex_4d.Thm_AvramDividend_Classical_chat03_both_named_passage_clocks_measurable
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.lowerExitClockExhaustion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (c : ℝ) :
    let A := fun n : ℕ => twoSidedExitDownTimeCorrected L (-(x+c+n))
    (∀ n, Measurable (A n)) ∧ (∀ ω, Monotone (fun n => A n ω)) ∧
    ∀ ω (t : ℝ≥0), ∃ n, (t : ℝ≥0∞) < A n ω := by sorry
