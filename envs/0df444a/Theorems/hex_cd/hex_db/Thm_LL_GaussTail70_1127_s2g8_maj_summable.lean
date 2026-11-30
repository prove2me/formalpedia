-- Prove2me | Theorems.hex_cd.hex_db.Thm_LL_GaussTail70_1127_s2g8_maj_summable
-- name    : LL_GaussTail70_1127.s2g8_maj_summable
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-27T12:31:48.907805+00:00
-- url     : https://prove2.me/theorems/cddb4bfa-6764-4845-896e-ef1bd089d65e
-- title:
--   The majorant series converges
-- statement:
--   With $a_n=\frac{(3\pi/2)^n}{n!}\,2^{n/2-3/4}\,\Gamma\!\big(\tfrac n2+\tfrac14\big)$, the series $\sum_{n\ge0}a_n$ is summable.
-- source:
--   H. A. Helfgott, Major arcs for Goldbach's problem, arXiv:1305.2897, section 4, the majorant of the power series in the twist parameter.

import Mathlib

open Real

namespace LL_GaussTail70_1127
theorem s2g8_maj_summable :
    Summable (fun n : ℕ => (3 * π / 2) ^ n / (n.factorial : ℝ) *
        ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) := by sorry
end LL_GaussTail70_1127
