-- Prove2me | Theorems.hex_60.hex_80.Thm_Noba2021_Bridges_independentFirstMarkAtCoreContinuity
-- name    : Noba2021.Bridges.independentFirstMarkAtCoreContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:00.273422+00:00
-- url     : https://prove2.me/theorems/6080a811-c900-5e22-9d96-6264a84b5ac0
-- title:
--   An independent diffuse first arrival occurs at a continuity time of the negative core
-- statement:
--   Encode the left/right comparison measurably; each càdlàg path has only countably many discontinuities.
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
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.independentFirstMarkAtCoreContinuity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ]
    (Y : Ω → ℝ≥0 → ℝ) (hY : Measurable Y) (hPath : ∀ᵐ ω ∂P, IsCadlag (Y ω)) :
    ∀ᵐ p ∂P.prod μ, 0<p.2 →
      Tendsto (fun u : ℝ => if u<0 then 0 else Y p.1 u.toNNReal)
        (𝓝[<] p.2) (𝓝 (Y p.1 p.2.toNNReal)) := by sorry
