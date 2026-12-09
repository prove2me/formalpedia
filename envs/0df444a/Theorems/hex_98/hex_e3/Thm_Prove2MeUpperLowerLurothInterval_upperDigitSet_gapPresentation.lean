-- Prove2me | Theorems.hex_98.hex_e3.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_gapPresentation
-- name    : Prove2MeUpperLowerLurothInterval.upperDigitSet_gapPresentation
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:50:33.935113+00:00
-- url     : https://prove2.me/theorems/98e3dcba-e263-53fb-8284-23debe44d26f
-- title:
--   Gap presentation and lateral thickness for upperDigitSet k
-- statement:
--   For $k \ge 3$, $\mathrm{upperDigitSet}(k)$ admits a right-to-left gap presentation on $[\mathrm{diameter}(k), 1]$ with lateral thickness bounds $\ell_A = \frac{W}{a}\frac{k-2}{k}$, $r_A = \frac{W}{a}$, and all gaps of width at most $a/2$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2, eq. 3)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_fb.hex_f2.Def_Prove2MeUpperLowerLurothInterval_GapPresentation
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.upperDigitSet_gapPresentation (k : ℕ) (hk : 3 ≤ k) : ∃ g : GapPresentation (upperDigitSet k) (((1 - diameter k) / diameter k) * (((k : ℝ) - 2) / (k : ℝ))) ((1 - diameter k) / diameter k), g.lo = diameter k ∧ g.hi = 1 ∧ ∀ n, (g.gaps n).2 - (g.gaps n).1 ≤ diameter k / 2 := by sorry
