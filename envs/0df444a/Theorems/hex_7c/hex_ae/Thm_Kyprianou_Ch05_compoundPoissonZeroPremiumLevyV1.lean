-- Prove2me | Theorems.hex_7c.hex_ae.Thm_Kyprianou_Ch05_compoundPoissonZeroPremiumLevyV1
-- name    : Kyprianou.Ch05.compoundPoissonZeroPremiumLevyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:32:09.970767+00:00
-- url     : https://prove2.me/theorems/7caed21e-c0d9-5fd6-9d16-e550eea12d2e
-- title:
--   Zero-premium compound Poisson surplus is a Levy process after zero-time normalisation
-- statement:
--   Zero-premium risk surplus has independent and stationary increments and càdlàg paths. After normalising its initial value pointwise, it is a Lévy process.
-- source:
--   Kyprianou (2006), Section 1.2.1

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.compoundPoissonZeroPremiumLevyV1
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (τ M : ℕ → Ω → ℝ) (r : ℝ≥0) (hr : 0 < r)
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hd : IsCompoundPoissonDriver τ M r F Q)
    (h0 : ∀ᵐ w ∂Q, Kyprianou.Ch01.riskSurplus τ M 0 0 0 w = 0) :
    IsLevyProcess (fun t w => if t = 0 then 0 else
      Kyprianou.Ch01.riskSurplus τ M 0 0 t w) Q := by sorry
