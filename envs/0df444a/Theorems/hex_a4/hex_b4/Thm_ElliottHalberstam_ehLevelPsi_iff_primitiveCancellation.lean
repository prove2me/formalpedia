-- Prove2me | Theorems.hex_a4.hex_b4.Thm_ElliottHalberstam_ehLevelPsi_iff_primitiveCancellation
-- name    : ElliottHalberstam.ehLevelPsi_iff_primitiveCancellation
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:49.862458+00:00
-- url     : https://prove2.me/theorems/a4b4fa05-b158-5f1f-ae09-d78235599c07
-- title:
--   The ψ form of EH(θ) is equivalent to primitive cancellation
-- statement:
--   For `θ < 1`, the `ψ` form `EHLevelPsi θ` of the Elliott–Halberstam estimate at level `θ` holds if and only if `PrimitiveCancellation θ`, the same estimate with each character replaced by its inducing primitive character. Both directions preserve the level, including at and above 1/2.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimitiveCancellation.lean#L128-L160

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ehLevelPsi_iff_primitiveCancellation {θ : ℝ} (hθ : θ < 1) :
    EHLevelPsi θ ↔ PrimitiveCancellation θ := by sorry
