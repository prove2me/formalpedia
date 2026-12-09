-- Prove2me | Theorems.hex_5b.hex_6f.Thm_Noba2021_Bridges_positiveIntervalAverageSlopes
-- name    : Noba2021.Bridges.positiveIntervalAverageSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:23:22.407815+00:00
-- url     : https://prove2.me/theorems/5b6f52e7-76b0-5b62-944e-2a3b2d4662fb
-- title:
--   Positive interval averaging preserves control slopes and has a uniform error
-- statement:
--   Average translation-invariant secant bounds and control the approximation by the original Lipschitz constant.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveIntervalAverageSlopes (w : ℝ → ℝ) (β ε : ℝ) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hw : Slopes w β) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    Slopes A β ∧ ∀ x, |A x-w x| ≤ 2*β*ε := by sorry
