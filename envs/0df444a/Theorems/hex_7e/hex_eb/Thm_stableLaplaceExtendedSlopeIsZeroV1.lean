-- Prove2me | Theorems.hex_7e.hex_eb.Thm_stableLaplaceExtendedSlopeIsZeroV1
-- name    : stableLaplaceExtendedSlopeIsZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:04:58.962998+00:00
-- url     : https://prove2.me/theorems/7eebef12-cb00-543a-b01e-cd1c62b40fa9
-- title:
--   Right derivative of a stable Laplace exponent
-- statement:
--   If the nonnegative Laplace exponent is a constant times theta to the power alpha, with alpha greater than one, its extended right derivative at zero is zero.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.3

import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem stableLaplaceExtendedSlopeIsZeroV1
    (psi : ℝ → ℝ) (alpha c : ℝ) (ha : 1 < alpha)
    (hf : ∀ theta : ℝ, 0 ≤ theta → psi theta = c * theta ^ alpha)
    (d : WithBot ℝ)
    (hd : Tendsto (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) : d = (0 : WithBot ℝ) := by sorry
