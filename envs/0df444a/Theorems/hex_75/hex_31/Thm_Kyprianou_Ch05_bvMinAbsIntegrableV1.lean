-- Prove2me | Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
-- name    : Kyprianou.Ch05.bvMinAbsIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:22.620154+00:00
-- url     : https://prove2.me/theorems/7531986b-7f27-4763-996e-35837d7828c8
-- title:
--   Integrability of the bounded variation Lévy truncation
-- statement:
--   Extract the integrability step from the already accepted Chapter 4 actual jump representation proof.
-- source:
--   Kyprianou (2006), Exercise 5.9; verified reuse bridges.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Theorems.hex_6f.hex_d9.Thm_ProbabilityTheory_IsLevyMeasure_lintegral_min_one_sq_lt_top
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.bvMinAbsIntegrableV1
    (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hsmall : (∫⁻ y in Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |y| ∂ν) < ⊤) :
    Integrable (fun x : ℝ => min (1 : ℝ) |x|) ν := by sorry
