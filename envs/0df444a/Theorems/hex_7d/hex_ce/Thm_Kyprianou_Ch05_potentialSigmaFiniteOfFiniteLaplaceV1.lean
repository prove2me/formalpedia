-- Prove2me | Theorems.hex_7d.hex_ce.Thm_Kyprianou_Ch05_potentialSigmaFiniteOfFiniteLaplaceV1
-- name    : Kyprianou.Ch05.potentialSigmaFiniteOfFiniteLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:31.350106+00:00
-- url     : https://prove2.me/theorems/7dce4b9e-0eff-5541-88be-2007ab77f15c
-- title:
--   potentialSigmaFiniteOfFiniteLaplaceV1
-- statement:
--   Every lower half-line has finite mass by comparison with its positive exponential lower bound; countably many such half-lines cover the real line.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.potentialSigmaFiniteOfFiniteLaplaceV1
    (U : Measure ℝ)
    (h : (∫⁻ z, ENNReal.ofReal (Real.exp (-z)) ∂U) < ⊤) :
    SigmaFinite U := by sorry
