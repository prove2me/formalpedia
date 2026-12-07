-- Prove2me | Theorems.hex_a9.hex_4c.Thm_Kyprianou_Ch10_Levy_cadlag_modification
-- name    : Kyprianou.Ch10.Levy.cadlag_modification
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:58:07.052332+00:00
-- url     : https://prove2.me/theorems/a94c6128-1a80-5c89-8b43-0b4d1ffdb1e7
-- title:
--   Everywhere-cadlag modification of a Levy process by gating on a measurable good set
-- statement:
--   For a Levy process $X$ with measurable time slices, there is a modification $Y$ that is cadlag for every sample point, agrees with $X$ at each fixed time almost surely, starts at $0$ everywhere, and has measurable time slices. The modification gates $X$ to $0$ off a measurable measure-one subset of the cadlag good set (the complement of the measurable hull of the bad set). This is the all-omega repackaging step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block C), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.cadlag_modification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω)) ∧
      (∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) ∧
      Y 0 = (fun _ => 0) ∧
      (∀ t, Measurable (Y t)) := by
  sorry
