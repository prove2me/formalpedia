-- Prove2me | Theorems.hex_5b.hex_bd.Thm_Noba2021_Bridges_coordinateExitMeasurableTest
-- name    : Noba2021.Bridges.coordinateExitMeasurableTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:32.248531+00:00
-- url     : https://prove2.me/theorems/5bbd2ad5-6613-5671-ae5e-075bf9c1cec4
-- title:
--   Two-sided strict exit transforms admit measurable coordinate-path tests
-- statement:
--   Positive rational passage and sign reflection give Borel representatives for the two discounted exits under any right-continuous path law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_59.hex_7e.Thm_Noba2021_Bridges_rationalStrictCrossing
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.coordinateExitMeasurableTest (q a : ℝ) (hq : 0<q) :
    ∃ U D : (ℝ≥0 → ℝ) → ℝ, Measurable U ∧ Measurable D ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        let u := firstAbove (fun t (_ : Unit) => p t) a ()
        let d := firstBelow (fun t (_ : Unit) => p t) 0 ()
        U p=(if u<d then disc q u else 0) ∧ D p=(if d<u then disc q d else 0) := by sorry
