-- Prove2me | Theorems.hex_b9.hex_18.Thm_MarkovScattering_MollerChain_nonneg_iff
-- name    : MarkovScattering.MollerChain.nonneg_iff
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:25:22.443434+00:00
-- url     : https://prove2.me/theorems/b918cf0d-895a-5949-9e1d-59b765baccd1
-- title:
--   Exact nonnegativity domain of the three-state Møller kernel
-- statement:
--   For real channel parameters with nonzero sum, every entry of the three-state transition matrix is nonnegative exactly when the product of the channel parameters is nonnegative.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/MollerChain.lean#L69-L99

import Definitions.hex_33.hex_b3.Def_MarkovScattering_MollerKernel
open MarkovScattering.MollerChain MarkovScattering.MollerChain.State

theorem MarkovScattering.MollerChain.nonneg_iff (y1 y2 : ℝ) (h : y1 + y2 ≠ 0) :
    (∀ x y, 0 ≤ Q y1 y2 x y) ↔ 0 ≤ y1 * y2 := by sorry
