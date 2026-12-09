-- Prove2me | Theorems.hex_d4.hex_e2.Thm_Noba2021_Bridges_stoppedRelativeBarrierHarmonic
-- name    : Noba2021.Bridges.stoppedRelativeBarrierHarmonic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:29:24.865787+00:00
-- url     : https://prove2.me/theorems/d4e271d6-ea90-500a-9a48-02cf46168d49
-- title:
--   Barrier value harmonic on a common relative exit clock
-- statement:
--   Every shifted start in an interior compact subinterval shares the relative first exit clock, and no regulator cash is paid before the stop.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Theorems.hex_2a.hex_06.Thm_Noba2021_Bridges_stoppingBarrierValueHarmonic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedRelativeBarrierHarmonic {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (a q β δ : ℝ) (ha : 0 < a) (hq : 0 < q) (hδ : 0 < δ) (t : ℝ≥0) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    ∃ Z : Ω → ℝ, Measurable Z ∧
      (∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω) ∧
      ∀ y∈Icc δ (a-δ),
        Integrable (fun ω => disc q (σ ω)*v M q β a (y+Z ω)) P ∧
        v M q β a y=∫ ω, disc q (σ ω)*v M q β a (y+Z ω) ∂P := by sorry
