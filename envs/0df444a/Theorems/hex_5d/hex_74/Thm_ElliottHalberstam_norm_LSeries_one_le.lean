-- Prove2me | Theorems.hex_5d.hex_74.Thm_ElliottHalberstam_norm_LSeries_one_le
-- name    : ElliottHalberstam.norm_LSeries_one_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:55:05.798171+00:00
-- url     : https://prove2.me/theorems/5d746f29-cd0b-56b5-b7d9-4d0f321cbb1e
-- title:
--   The zeta series near Re s = 1
-- statement:
--   For $\mathrm{Re}\,s \ge 1$ with $s \ne 1$,
--   $$\Big|\sum_{n\ge1}n^{-s}\Big| \le \frac{2}{|s-1|} + 6(1 + \log|s|),$$
--   the left side being Mathlib's `LSeries 1 s`.
--
--   _Role:_ the upper bound for $\zeta(s)$ used for the principal character.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L524-L582

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]

theorem ElliottHalberstam.norm_LSeries_one_le {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by sorry
