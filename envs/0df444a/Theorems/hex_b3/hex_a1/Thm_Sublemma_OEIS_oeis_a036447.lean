-- Prove2me | Theorems.hex_b3.hex_a1.Thm_Sublemma_OEIS_oeis_a036447
-- name    : Sublemma.OEIS.oeis_a036447
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:51.65897+00:00
-- url     : https://prove2.me/theorems/b3a12549-0f67-5490-a4d3-569167baad66
-- title:
--   OEIS A036447 — double and reverse digits
-- statement:
--   # OEIS A036447 — double and reverse digits
--
--   Vaclav Kotesovec conjectured that the nth roots of this sequence converge to
--   the square root of 10.
--
--   Source: https://oeis.org/A036447
--   Credit: @gblacher2
-- source:
--   https://oeis.org/A036447

import Mathlib
import Mathlib.Tactic
import Definitions.hex_21.hex_81.Def_Sublemma_Rem_oeis_a036447

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a036447 :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt 10)) := by sorry
end Sublemma.OEIS
