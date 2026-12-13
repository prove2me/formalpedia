-- Prove2me | Theorems.hex_ad.hex_d3.Thm_KLP2012_Bridges_controlledStepRemainder
-- name    : KLP2012.Bridges.controlledStepRemainder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:50.8777+00:00
-- url     : https://prove2.me/theorems/add332d5-6460-5108-a42d-bf393fc3b059
-- title:
--   Bound the finite-grid controlled payment approximation error
-- statement:
--   Use the derivative bound and its Lipschitz constant on the actual payment segment; multiply by the payment amount.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.controlledStepRemainder (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (M L : ℝ) (hM : ∀ z, ‖deriv f z‖≤M)
    (hL : ∀ y z : ℝ, ‖deriv f y-deriv f z‖≤L*‖y-z‖)
    (hL0 : 0≤L) (x j d : ℝ) (hd : 0≤d) :
    ‖f (x+j-d)-f (x+j)+d*deriv f x‖≤d*min (2*M) (L*(‖j‖+d))  := by sorry
