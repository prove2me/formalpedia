-- Prove2me | Theorems.hex_c9.hex_93.Thm_Noba2018_Periodic_Bridges_rightTangentExtension
-- name    : Noba2018.Periodic.Bridges.rightTangentExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:39:10.509092+00:00
-- url     : https://prove2.me/theorems/c993e38c-0c1a-524e-8240-8adf783390de
-- title:
--   C¹ extension by the tangent line
-- statement:
--   Extend the input linearly to the left of the barrier with the same derivative at the joining point.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.rightTangentExtension (f f' : ℝ → ℝ) (b : ℝ)
    (hd : ∀ x ≥ b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Ici b)) :
    ∃ F F' : ℝ → ℝ, (∀ x ≥ b, F x = f x ∧ F' x = f' x) ∧
      (∀ x, HasDerivAt F (F' x) x) ∧ Continuous F' := by sorry
