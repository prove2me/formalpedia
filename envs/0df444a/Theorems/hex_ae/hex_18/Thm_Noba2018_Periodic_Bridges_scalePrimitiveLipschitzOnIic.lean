-- Prove2me | Theorems.hex_ae.hex_18.Thm_Noba2018_Periodic_Bridges_scalePrimitiveLipschitzOnIic
-- name    : Noba2018.Periodic.Bridges.scalePrimitiveLipschitzOnIic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:39:21.622331+00:00
-- url     : https://prove2.me/theorems/ae186608-93b0-5b7d-9653-5669cdfc37c8
-- title:
--   Global left-band Lipschitz bound for the scale primitive
-- statement:
--   An increasing nonnegative scale is bounded above by its value at the right endpoint.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
open MeasureTheory Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scalePrimitiveLipschitzOnIic (A : ℝ → ℝ) (hA : Monotone A) (hn : ∀ x, 0 ≤ A x) (R : ℝ) :
    LipschitzOnWith (Real.toNNReal (A R)) (Wbar A) (Iic R) := by sorry
