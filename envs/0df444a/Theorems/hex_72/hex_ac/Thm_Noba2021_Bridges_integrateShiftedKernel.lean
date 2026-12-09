-- Prove2me | Theorems.hex_72.hex_ac.Thm_Noba2021_Bridges_integrateShiftedKernel
-- name    : Noba2021.Bridges.integrateShiftedKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:40:18.144827+00:00
-- url     : https://prove2.me/theorems/72ac6b93-5c8e-5d73-a9fb-6d9237cb3390
-- title:
--   Fubini for the primitive of a shifted integrable kernel
-- statement:
--   Use translation invariance and dominated product integrability before swapping space and primitive time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.integrateShiftedKernel (f g : ℝ → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (hg : Measurable g) (C : ℝ) (hC : ∀ t, ‖g t‖ ≤ C) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y : ℝ, g y * (∫ t in 0..x, f (t-y))) =
      ∫ t in 0..x, ∫ z : ℝ, f z * g (t-z) := by sorry
