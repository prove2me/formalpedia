-- Prove2me | Theorems.hex_d2.hex_ef.Thm_Mata2024_Bridges_lowerRegularNotCompoundPoisson
-- name    : Mata2024.Bridges.lowerRegularNotCompoundPoisson
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:23:40.247751+00:00
-- url     : https://prove2.me/theorems/d2efc9ed-6c77-5325-96d6-3103a41a7e2a
-- title:
--   Lower Regular Not Compound Poisson
-- statement:
--   Lower Regular Not Compound Poisson. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.lowerRegularNotCompoundPoisson {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hReg : ∀ᵐ ω ∂P, firstBelow M.X 0 ω = 0) :
    ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P M.X := by sorry
