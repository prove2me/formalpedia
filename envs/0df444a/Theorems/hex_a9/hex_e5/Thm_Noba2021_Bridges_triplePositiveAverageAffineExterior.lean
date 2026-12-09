-- Prove2me | Theorems.hex_a9.hex_e5.Thm_Noba2021_Bridges_triplePositiveAverageAffineExterior
-- name    : Noba2021.Bridges.triplePositiveAverageAffineExterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:33.583019+00:00
-- url     : https://prove2.me/theorems/a9e542c5-fea9-53a8-8802-8af98437ae7f
-- title:
--   Triple positive averaging extends the unit-slope exterior down by three mesh shifts
-- statement:
--   Every argument in the shifted averaging interval is already in the affine region, even for the zero-width comparison.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.triplePositiveAverageAffineExterior (w : ℝ → ℝ) (hw : Continuous w) (a ε : ℝ) (hε : 0<ε)
    (hAff : ∀ x y, a ≤ x → a ≤ y → w y-w x=y-x) :
    let A (f : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε,f (x+s))/ε
    let G := A (A (A w))
    ∀ x y, a-3*ε ≤ x → a-3*ε ≤ y → G y-G x=y-x := by sorry
