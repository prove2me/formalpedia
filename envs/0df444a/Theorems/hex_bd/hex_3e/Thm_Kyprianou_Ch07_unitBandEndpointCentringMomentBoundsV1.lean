-- Prove2me | Theorems.hex_bd.hex_3e.Thm_Kyprianou_Ch07_unitBandEndpointCentringMomentBoundsV1
-- name    : Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:19:37.998551+00:00
-- url     : https://prove2.me/theorems/bd3e33e5-c677-5666-9722-3f353f5cf86d
-- title:
--   Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1 from oversized parent candidate 5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2.
-- source:
--   candidate-decomposition:3b0eded5-6f19-520e-8f2e-77a5297ac504:5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.unitBandEndpointCentringMomentBoundsV1
    (Pi : Measure ℝ) (Kp Kn : NNReal) :
    let Pi' := Pi.restrict (Icc (-1) 1) + (Kp : ENNReal) • Measure.dirac 1 + (Kn : ENNReal) • Measure.dirac (-1)
    Pi' (Icc (-1) 1)ᶜ = 0 ∧
    (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi') =
      (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (Kp : ENNReal) ∧
    ∀ x : ℝ, (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi) ≤
      (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi') := by sorry
