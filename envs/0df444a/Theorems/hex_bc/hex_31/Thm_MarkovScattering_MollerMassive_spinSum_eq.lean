-- Prove2me | Theorems.hex_bc.hex_31.Thm_MarkovScattering_MollerMassive_spinSum_eq
-- name    : MarkovScattering.MollerMassive.spinSum_eq
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:25:22.367921+00:00
-- url     : https://prove2.me/theorems/bc3113d0-9699-5549-9656-7d84e5965f36
-- title:
--   Spin average of the sixteen supplied massive Møller amplitudes
-- statement:
--   For nonnegative squared mass ratio, positive channel ratio $r$, and $R=r+2+1/r$, one quarter of the sum of the sixteen squared helicity amplitudes is $(2+κ)^2R(R-3)+4(1+R)$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerMassive.lean#L137-L163

import Definitions.hex_a9.hex_16.Def_MarkovScattering_MollerHelicityTable
open MarkovScattering.MollerMassive MarkovScattering.MollerObservables

theorem MarkovScattering.MollerMassive.spinSum_eq {κ R r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hR : R = r + 2 + 1 / r) :
    spinSum κ R r = (2 + κ) ^ 2 * R * (R - 3) + 4 * (1 + R) := by sorry
