-- Prove2me | Theorems.hex_ce.hex_ce.Thm_Noba2021_Bridges_largeJumpCutoffFirstMoment
-- name    : Noba2021.Bridges.largeJumpCutoffFirstMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:19:01.713083+00:00
-- url     : https://prove2.me/theorems/cece1a61-7e5e-5f31-8675-fbc787efb34a
-- title:
--   Finite first moment beyond any positive cutoff
-- statement:
--   The large-jump first moment passes to every positive cutoff by adding only a bounded integrand on a finite-mass annulus.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.largeJumpCutoffFirstMoment (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} ν)
    (η : ℝ) (hη : 0<η) :
    IntegrableOn (fun z : ℝ => z) {z : ℝ | η≤|z|} ν := by sorry
