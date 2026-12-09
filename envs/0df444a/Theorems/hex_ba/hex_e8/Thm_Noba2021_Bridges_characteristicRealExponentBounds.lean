-- Prove2me | Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
-- name    : Noba2021.Bridges.characteristicRealExponentBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:48:35.497946+00:00
-- url     : https://prove2.me/theorems/bae8e126-8439-595b-9c51-1c65095d7930
-- title:
--   Characteristic deficit bounded by exponent parts
-- statement:
--   For a uniformly lower-bounded nonpositive real exponent part, the real characteristic deficit is comparable to the negative real part up to a quadratic imaginary remainder.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Mathlib
set_option autoImplicit false

theorem Noba2021.Bridges.characteristicRealExponentBounds (z : ℂ) (C : ℝ) (h0 : z.re ≤ 0) (hC : -C ≤ z.re) :
    0 ≤ 1 - (Complex.exp z).re ∧
    -z.re ≤ Real.exp C * (1 - (Complex.exp z).re) ∧
    1 - (Complex.exp z).re ≤ -z.re + z.im^2/2 := by sorry
