-- Prove2me | Theorems.hex_b9.hex_d4.Thm_ElliottHalberstam_inv_one_sub_stdAddChar_le
-- name    : ElliottHalberstam.inv_one_sub_stdAddChar_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:39:38.067207+00:00
-- url     : https://prove2.me/theorems/b9d4dcbe-304a-563c-ba9f-573b924a8d4f
-- title:
--   1/(P|1 − e(−n/P)|) ≤ (1/4)(1/n + 1/(P − n))
-- statement:
--   For natural $0 < n < P$,
--   $$\frac{|1 - e(-n/P)|^{-1}}{P} \le \frac14\Big(\frac1n + \frac{1}{P-n}\Big),$$
--   where $e(x) = e^{2\pi i x}$.
--
--   _Role:_ bounds the terms of the decoupling constant.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L165-L212

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.inv_one_sub_stdAddChar_le {n : ℕ} (hn0 : 0 < n) (hnP : n < P) :
    ‖(1 - ZMod.stdAddChar (-(n : ZMod P)) : ℂ)⁻¹‖ / P ≤
      1 / 4 * (1 / (n : ℝ) + 1 / ((P - n : ℕ) : ℝ)) := by sorry
