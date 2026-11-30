-- Prove2me | Theorems.hex_7d.hex_92.Thm_Kyprianou_Ch02_sourceFaithfulGaussianDriftStationaryIncrementsV1
-- name    : Kyprianou.Ch02.sourceFaithfulGaussianDriftStationaryIncrementsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T22:07:20.663347+00:00
-- url     : https://prove2.me/theorems/7d925b08-a8dd-4ff9-8373-93cbee84d38e
-- title:
--   Stationarity of increments of a scaled drifted Brownian process
-- statement:
--   Stationarity of increments of a scaled drifted Brownian process, using Brownian increment independence, Gaussian increment laws, and invariance under deterministic scaling and linear drift.
-- source:
--   Kyprianou (2006), Chapter 2, Gaussian Lévy-Itô component

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem sourceFaithfulGaussianDriftStationaryIncrementsV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : ℝ) (σ : ℝ≥0)
    (B : LevyStochCalc.Brownian.BrownianMotion P)
    (hB0 : ∀ ω : Ω, B.W 0 ω = 0) :
    ProbabilityTheory.HasStationaryIncrements (fun (t : ℝ≥0) (ω : Ω) => (σ : ℝ) * B.W (t : ℝ) ω - a * (t : ℝ)) P
    := by sorry
end Kyprianou.Ch02
