-- Prove2me | Theorems.hex_c9.hex_1a.Thm_MarkovScattering_Spacetime_axialVelocityJump_shell
-- name    : MarkovScattering.Spacetime.axialVelocityJump_shell
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:42:23.703602+00:00
-- url     : https://prove2.me/theorems/c91aefa5-5d18-552e-89c4-e3dd6dbcdad5
-- title:
--   The two-phase axial generator realizes the positive square-root energy
-- statement:
--   For γ>0 and signed axial tilt q, the choice E=√(γ²+q²) lies strictly above |q|, obeys E²−q²=γ², and admits two positive phase functions at eigenvalue E−γ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L186-L198

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialVelocityJump_shell (γ q : ℝ) (hγ : 0 < γ) :
    let E := Real.sqrt (γ ^ 2 + q ^ 2)
    |q| < E ∧ E ^ 2 - q ^ 2 = γ ^ 2 ∧
      ∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f := by sorry
