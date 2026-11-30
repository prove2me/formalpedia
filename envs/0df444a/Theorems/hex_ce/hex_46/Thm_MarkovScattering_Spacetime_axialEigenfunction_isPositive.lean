-- Prove2me | Theorems.hex_ce.hex_46.Thm_MarkovScattering_Spacetime_axialEigenfunction_isPositive
-- name    : MarkovScattering.Spacetime.axialEigenfunction_isPositive
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:40:06.643346+00:00
-- url     : https://prove2.me/theorems/ce467912-b6ad-5049-99aa-bef8d2723474
-- title:
--   Explicit positive two-phase axial eigenfunction on the shell
-- statement:
--   For γ>0, E>|q| and E²−q²=γ², the two model phase functions (E−qc)⁻² and [γ(E−qc)]⁻¹ are positive for every c∈[−1,1] and satisfy the tilted-generator eigenpair equations with eigenvalue E−γ.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L85-L101

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialEigenfunction_isPositive {γ E q : ℝ} (hγ : 0 < γ) (hE : |q| < E)
    (hmass : E ^ 2 - q ^ 2 = γ ^ 2) :
    IsPositiveAxialEigenpair γ q E (axialEigenfunction γ E q) := by sorry
