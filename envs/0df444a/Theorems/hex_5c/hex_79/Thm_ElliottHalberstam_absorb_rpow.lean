-- Prove2me | Theorems.hex_5c.hex_79.Thm_ElliottHalberstam_absorb_rpow
-- name    : ElliottHalberstam.absorb_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:06:31.66493+00:00
-- url     : https://prove2.me/theorems/5c797375-d6ec-5f8c-bb57-8a93c4db9807
-- title:
--   Powers of log x are smaller than x / (log x)^A
-- statement:
--   For $\kappa \ge 0$ and $A > 0$ there is $C > 0$ with
--   $$(\log x)^{\kappa} \le C\,\frac{x}{(\log x)^{A}} \qquad\text{for all } x > 2.$$
--
--   _Role:_ absorbs lower-order terms into the Siegel–Walfisz error.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszReduction.lean#L37-L49

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.absorb_rpow {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → Real.log x ^ κ ≤ C * (x / Real.log x ^ A) := by sorry
