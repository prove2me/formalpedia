-- Prove2me | Theorems.hex_50.hex_61.Thm_Noba2021_Bridges_stoppedCompetingExitContinuation
-- name    : Noba2021.Bridges.stoppedCompetingExitContinuation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:41.534683+00:00
-- url     : https://prove2.me/theorems/50618aa5-f875-5f40-8b39-f7e7d0f9a007
-- title:
--   At a stopping time before or at exit, both discounted exit payoffs use their exact continued state
-- statement:
--   Use measurable coordinate tests and the strong Markov identity, preserving the equality case at overshoots.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedCompetingExitContinuation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (q a x : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
    let U (ω : Ω) := firstAbove (fun t w => x+M.X (s w+t) w) a ω
    let D (ω : Ω) := firstBelow (fun t w => x+M.X (s w+t) w) 0 ω
    (∫ ω,H ω*(if U ω<D ω then disc q (U ω) else 0) ∂P) =
      (∫ ω,H ω*phiUp M q a (x+M.X (s ω) ω) ∂P) ∧
    (∫ ω,H ω*(if D ω<U ω then disc q (D ω) else 0) ∂P) =
      (∫ ω,H ω*phiDown M q a (x+M.X (s ω) ω) ∂P) := by sorry
