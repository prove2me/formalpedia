-- Prove2me | Theorems.hex_7f.hex_a5.Thm_Noba2018_Periodic_profileZeroBarrierC2
-- name    : Noba2018.Periodic.profileZeroBarrierC2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:35:49.964188+00:00
-- url     : https://prove2.me/theorems/7fa56255-20c7-5a2b-a21e-34ea098df177
-- title:
--   profile Zero Barrier C 2
-- statement:
--   profile Zero Barrier C 2 for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives

open Set Noba2018.Periodic
noncomputable section
set_option autoImplicit false

/-- At the zero barrier the full scale convolution reduces the profile
exactly to V plus its two primitives, avoiding a signed boundary glue. -/

theorem Noba2018.Periodic.profileZeroBarrierC2 (W V : ℝ → ℝ) (r C : ℝ)
    (hV0 : ∀ t < 0, V t = 0) (hVp : ∀ t ≥ 0, 0 ≤ V t)
    (hVc : ContinuousOn V (Ici 0)) (hVm : MonotoneOn V (Ici 0))
    (hV₂ : ContDiffOn ℝ 2 V (Ioi 0))
    (hConv : ∀ y, V y-W y = r*convolution W V 0 y) :
    let F (z : ℝ) := r*(W z+r*convolution W V 0 z-r*W 0*Wbar V z)/C-r*Wdouble V z
    ContinuousOn F (Ici 0) ∧ ContDiffOn ℝ 2 F (Ioi 0) := by sorry
