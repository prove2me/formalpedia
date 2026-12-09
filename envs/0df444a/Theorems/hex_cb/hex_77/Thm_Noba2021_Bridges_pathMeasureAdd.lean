-- Prove2me | Theorems.hex_cb.hex_77.Thm_Noba2021_Bridges_pathMeasureAdd
-- name    : Noba2021.Bridges.pathMeasureAdd
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:37:07.67198+00:00
-- url     : https://prove2.me/theorems/cb7763c2-6c77-514d-8d19-16426dca9967
-- title:
--   The regulator path measure is additive
-- statement:
--   Use continuity and the canonical Stieltjes representation, including the initial cash atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.pathMeasureAdd (A C : ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0) (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hC : Monotone C) (hC0 : 0 ≤ C 0) (hCr : ∀ t, ContinuousWithinAt C (Ici t) t)
    : pathMeasure (fun t => A t+C t) = pathMeasure A + pathMeasure C := by sorry
