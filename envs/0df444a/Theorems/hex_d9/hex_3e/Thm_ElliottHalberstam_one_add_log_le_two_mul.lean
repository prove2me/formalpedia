-- Prove2me | Theorems.hex_d9.hex_3e.Thm_ElliottHalberstam_one_add_log_le_two_mul
-- name    : ElliottHalberstam.one_add_log_le_two_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:56:12.600545+00:00
-- url     : https://prove2.me/theorems/d93e17c8-12d5-58e3-9fba-3ccb1be59429
-- title:
--   1 + log(q r′) ≤ 2(1 + log(q r)) when 1 ≤ r′ ≤ 2r
-- statement:
--   For $q \ge 1$ and reals $r, r' \ge 1$ with $r' \le 2r$,
--   $$1 + \log(qr') \le 2\big(1 + \log(qr)\big).$$
--
--   _Role:_ compares the logarithmic factors at $s$ and $2s$ in the 3-4-1 argument.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionLowerBounds.lean#L154-L167

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.one_add_log_le_two_mul {q : ℕ} [NeZero q] {r r' : ℝ} (hr1 : 1 ≤ r) (hr' : 1 ≤ r')
    (h : r' ≤ 2 * r) :
    1 + Real.log (q * r') ≤ 2 * (1 + Real.log (q * r)) := by sorry
