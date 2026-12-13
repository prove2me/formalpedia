-- Prove2me | Theorems.hex_9f.hex_26.Thm_ElliottHalberstam_inv_totient_le
-- name    : ElliottHalberstam.inv_totient_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:06:56.67408+00:00
-- url     : https://prove2.me/theorems/9f26b8f0-b422-50d7-8f0b-963edfed2c3b
-- title:
--   A lower bound for Euler's totient
-- statement:
--   For every integer $q \ge 1$,
--   $$\frac{1}{\varphi(q)} \le \frac{3}{\sqrt q}.$$
--
--   _Role:_ an elementary bound used for the trivial estimate.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszReduction.lean#L51-L80

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.inv_totient_le {q : ℕ} (hq : 1 ≤ q) : ((q.totient : ℝ))⁻¹ ≤ 3 / √(q : ℝ) := by sorry
