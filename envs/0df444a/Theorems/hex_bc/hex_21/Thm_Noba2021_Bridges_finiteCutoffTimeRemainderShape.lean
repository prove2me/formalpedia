-- Prove2me | Theorems.hex_bc.hex_21.Thm_Noba2021_Bridges_finiteCutoffTimeRemainderShape
-- name    : Noba2021.Bridges.finiteCutoffTimeRemainderShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:15:28.646911+00:00
-- url     : https://prove2.me/theorems/bc21ea00-8a7a-5e09-a094-bf681c2b9788
-- title:
--   Finite-jump Gaussian remainder is O(time to the three-halves)
-- statement:
--   Collect the Gaussian, double-jump and mixed-shift errors into a state-independent constant times time times its square root.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteCutoffTimeRemainderShape (b C E u v L r m t : ℝ)
    (hC : 0  ≤  C) (hE : 0  ≤  E) (hu : 0  ≤  u) (hv : 0  ≤  v)
    (hL : 0  ≤  L) (hr : 0  ≤  r) (hm : 0  ≤  m) (ht : t ∈ Icc (0:ℝ) 1) :
    let R₁ := E/2*(b*t)^2+4*C*((|b * t|) ^ 3+(Real.sqrt t)^3*v)
    let R₂ := 2*L*r*m*t^2
    let R₃ := t*2*L*r*(|b * t|+(Real.sqrt t)*u)
    let K := E/2*b^2+4*C*((|b|) ^ 3+v)+2*L*r*m+2*L*r*(|b| + u)
    0  ≤  K ∧ R₁+R₂+R₃ ≤ K*(t*Real.sqrt t) := by sorry
