-- Prove2me | Theorems.hex_85.hex_1f.Thm_ElliottHalberstam_exists_div_log_rpow_le
-- name    : ElliottHalberstam.exists_div_log_rpow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:51:35.968177+00:00
-- url     : https://prove2.me/theorems/851f7994-fc9e-5234-b6a3-10af839db6d1
-- title:
--   y/(log y)^A is almost increasing
-- statement:
--   For every $A > 0$ there is $K > 0$ such that for all reals $2 \le y \le x$,
--   $$\frac{y}{(\log y)^A} \le K\,\frac{x}{(\log x)^A}.$$
--
--   _Role:_ lets bounds at smaller arguments be dominated by the bound at $x$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L177-L214

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.exists_div_log_rpow_le {A : ℝ} (hA : 0 < A) :
    ∃ K > (0 : ℝ), ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      y / Real.log y ^ A ≤ K * x / Real.log x ^ A := by sorry
