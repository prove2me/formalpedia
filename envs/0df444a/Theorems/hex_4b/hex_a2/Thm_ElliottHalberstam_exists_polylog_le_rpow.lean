-- Prove2me | Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
-- name    : ElliottHalberstam.exists_polylog_le_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:31:50.311973+00:00
-- url     : https://prove2.me/theorems/4ba2cfa7-21d0-5362-b219-b7503d845d1f
-- title:
--   Powers of 2 + log x are dominated by any positive power of x
-- statement:
--   For all $B > 0$ and $\delta > 0$ there is $K > 0$ such that for all $x \ge 1$,
--   $$(2 + \log x)^B \le K\, x^\delta .$$
--
--   _Role:_ a standard estimate used to absorb logarithmic factors.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L318-L336

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.exists_polylog_le_rpow {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ B ≤ K * x ^ δ := by sorry
