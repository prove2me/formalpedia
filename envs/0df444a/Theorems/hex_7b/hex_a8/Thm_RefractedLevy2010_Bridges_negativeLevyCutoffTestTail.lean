-- Prove2me | Theorems.hex_7b.hex_a8.Thm_RefractedLevy2010_Bridges_negativeLevyCutoffTestTail
-- name    : RefractedLevy2010.Bridges.negativeLevyCutoffTestTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:19:23.323539+00:00
-- url     : https://prove2.me/theorems/7ba8f107-fc1d-53c7-aca0-d5e467f916b6
-- title:
--   Exact L² shell bound for negative cutoff marks
-- statement:
--   Exact L² shell bound for negative cutoff marks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.negativeLevyCutoffTestTail (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν) (T : ℝ≥0) :
    let m := (volume : Measure ℝ).prod ν
    let Cut (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    let F (n : ℕ) := (Ioc (0:ℝ) (T:ℝ) ×ˢ Cut n).indicator (fun z : ℝ × ℝ => z.2)
    let Rem (n : ℕ) := ∫⁻ z in Ioo (-1:ℝ) 1 ∩ {z : ℝ | |z| < ((n:ℝ)+1)⁻¹},
        ENNReal.ofReal (z^2) ∂ν
    Tendsto Rem atTop (𝓝 0) ∧
    ∀ n k : ℕ, n ≤ k →
      (eLpNorm (fun z => F k z-F n z) 2 m)^2 ≤ ENNReal.ofReal (T:ℝ)*Rem n  := by sorry
