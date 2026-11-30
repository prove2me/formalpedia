-- Prove2me | Theorems.hex_66.hex_28.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_iff_minkowski
-- name    : MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:41:43.039391+00:00
-- url     : https://prove2.me/theorems/6628a0f0-f024-44bd-a8e2-057044377a74
-- title:
--   The positive axial branch equals the future energy shell
-- statement:
--   With uniform axial redraw and equal positive phase rates γ, a positive eigenpair at tilted-generator eigenvalue E−γ exists if and only if E>0 and E²−q²=γ².
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L172-L184

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski {γ q E : ℝ} (hγ : 0 < γ) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      0 < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 := by sorry
