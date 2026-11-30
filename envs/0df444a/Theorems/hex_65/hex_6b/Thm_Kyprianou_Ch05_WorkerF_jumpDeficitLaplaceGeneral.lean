-- Prove2me | Theorems.hex_65.hex_6b.Thm_Kyprianou_Ch05_WorkerF_jumpDeficitLaplaceGeneral
-- name    : Kyprianou.Ch05.WorkerF.jumpDeficitLaplaceGeneral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:21:28.583823+00:00
-- url     : https://prove2.me/theorems/656bb978-b6b4-48d9-bcd6-fb3d11573b98
-- title:
--   jumpDeficitLaplaceGeneral
-- statement:
--   The verified jump deficit calculation has no dependence on infinite jump activity; retain exactly its proof with that hypothesis removed.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.jumpDeficitLaplaceGeneral
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (θ : ℝ) (hθ : 0 < θ) :
    0 ≤ (Phi θ - eta - d*θ)/θ ∧
    (∫⁻ z, ENNReal.ofReal ((1-Real.exp (-θ*z))/θ) ∂Pi) =
      ENNReal.ofReal ((Phi θ - eta - d*θ)/θ) := by
  sorry
