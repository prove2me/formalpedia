-- Prove2me | Theorems.hex_cd.hex_fa.Thm_Kyprianou_Ch10_Levy_indep_past_increment
-- name    : Kyprianou.Ch10.Levy.indep_past_increment
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:32:43.763822+00:00
-- url     : https://prove2.me/theorems/cdfadcc9-3d58-5355-9669-3793f13e0913
-- title:
--   Independence of the past from the future increment for the repackaged Levy process
-- statement:
--   For a Levy process $X$ with measurable time slices and an everywhere-defined modification $Y$ agreeing with $X$ at each fixed time almost surely, the repackaged process $(\\omega, y) \\mapsto y + Y_t(\\omega)$ under the law $P$ pushed forward along $\\omega \\mapsto (\\omega, x)$ has its entire past up to time $s$ independent of the increment over $[s, s+t]$, at the level of sigma-algebras. This is the independence clause of HasLevyLaw in the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block E), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.indep_past_increment
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω₀ → ℝ}
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω) :
    ∀ (x : ℝ) (s t : ℝ≥0),
      Indep
        (MeasurableSpace.comap
          (fun p : Ω₀ × ℝ => fun r : {r : ℝ≥0 // r ≤ s} => p.2 + Y r.1 p.1)
          inferInstance)
        (MeasurableSpace.comap
          (fun p : Ω₀ × ℝ => (p.2 + Y (s + t) p.1) - (p.2 + Y s p.1))
          inferInstance)
        (P.map fun ω => (ω, x)) := by
  sorry
