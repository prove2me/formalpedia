-- Prove2me | Theorems.hex_7f.hex_c3.Thm_Kyprianou_Ch10_Levy_hasLevyLaw_mk
-- name    : Kyprianou.Ch10.Levy.hasLevyLaw_mk
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T03:32:43.788472+00:00
-- url     : https://prove2.me/theorems/7fc3b1bc-f494-51f8-af68-727934f96fea
-- title:
--   Assembly of HasLevyLaw for the repackaged Levy process
-- statement:
--   Given a Levy process $X$ with measurable time slices, an everywhere-cadlag modification $Y$ agreeing with $X$ at each fixed time almost surely, and a PositiveJumpPaths structure on the product space with path $y + Y_t(\\omega)$ and law $x \\mapsto P$ pushed forward along $\\omega \\mapsto (\\omega, x)$, the structure satisfies HasLevyLaw: right-continuous paths, stationary increments, and independence of the past from future increments. This assembles the HasLevyLaw half of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block E), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.hasLevyLaw_mk
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω₀ → ℝ}
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXmeas : ∀ t, Measurable (X t))
    (hYmeas : ∀ t, Measurable (Y t))
    (hYae : ∀ t, ∀ᵐ ω ∂P, Y t ω = X t ω)
    (hYcadlag : ∀ ω, ProbabilityTheory.IsCadlag (fun t => Y t ω))
    {Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ)}
    (hpath : Xp.path = fun t p => p.2 + Y t p.1)
    (hlaw : Xp.law = fun x => P.map fun ω => (ω, x)) :
    Kyprianou.Ch10.Levy.HasLevyLaw Xp := by
  sorry
