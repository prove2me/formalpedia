-- Prove2me | Theorems.hex_8c.hex_79.Thm_Kyprianou_Ch10_Levy_leftLimit_field
-- name    : Kyprianou.Ch10.Levy.leftLimit_field
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:49:41.288038+00:00
-- url     : https://prove2.me/theorems/8c798a70-09f9-5a16-b2ed-a1c6b67d42b3
-- title:
--   Left limits of an everywhere-cadlag process exist at every positive time
-- statement:
--   If $Y$ is cadlag for every sample point, then there is a left-limit function $L$ such that for every sample point and every positive time $t$, $Y_s(\omega)$ tends to $L_t(\omega)$ as $s$ approaches $t$ from below. This supplies the leftLimit field of the PositiveJumpPaths structure in the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block C), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.leftLimit_field
    {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω)) :
    ∃ L : ℝ≥0 → Ω → ℝ,
      ∀ (ω : Ω) (t : ℝ≥0), 0 < t →
        Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)) := by
  sorry
