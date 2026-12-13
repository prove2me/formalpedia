-- Prove2me | Theorems.hex_c4.hex_cf.Thm_RefractedLevy2010_Bridges_occupationClockExhaustion
-- name    : RefractedLevy2010.Bridges.occupationClockExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:05.191675+00:00
-- url     : https://prove2.me/theorems/c4cff359-17c2-5b95-94be-d6b35e719db4
-- title:
--   Occupation respects monotone exhaustion of stopping clocks
-- statement:
--   Apply monotone convergence in the time and probability variables to the measurable discounted reward.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.occupationClockExhaustion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U)) (q : ℝ)
    (Tn : ℕ → Ω → ℝ≥0∞) (T : Ω → ℝ≥0∞)
    (hTm : ∀ n, Measurable (Tn n)) (hMonoT : Monotone Tn)
    (hSup : ∀ ω, (⨆ n, Tn n ω) = T ω)
    (B : Set ℝ) (hB : MeasurableSet B) :
    Tendsto (fun n => occupation P U q (Tn n) B) atTop (𝓝 (occupation P U q T B))  := by sorry
