-- Prove2me | Theorems.hex_58.hex_be.Thm_Noba2018_Periodic_candidateParameterSupLimits
-- name    : Noba2018.Periodic.candidateParameterSupLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:16.97407+00:00
-- url     : https://prove2.me/theorems/58beacdf-2fbc-5270-9c1a-840c17277642
-- title:
--   candidate Parameter Sup Limits
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Barrier-supremum parameter arguments: monotonicity requires only persistence
of the nonnegative sign, not monotonicity of the unnormalised score. -/

theorem Noba2018.Periodic.candidateParameterSupLimits (h : ℝ → ℝ → ℝ) (c : ℝ)
    (hbound : ∀ r > 0, ∀ x ∈ insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h r x}, x ≤ c)
    (hmono : ∀ x > 0, ∀ r > 0, ∀ s ≥ r, 0 ≤ h r x → 0 ≤ h s x)
    (hlarge : ∀ x, 0 < x → x < c → ∀ᶠ r in atTop, 0 ≤ h r x)
    (hsmall : ∀ x > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), h r x < 0)
    (hinterval : ∀ r > 0, ∀ x > 0, x < sSup (insert 0 {y : ℝ | 0 < y ∧ 0 ≤ h r y}) →
      0 ≤ h r x) :
    let b := fun r => sSup (insert 0 {x : ℝ | 0 < x ∧ 0 ≤ h r x})
    MonotoneOn b (Ioi 0) ∧ Tendsto b atTop (𝓝 c) ∧ Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0) := by sorry
