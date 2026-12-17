-- Prove2me | Theorems.hex_d2.hex_c8.Thm_Sublemma_OEIS_oeis_a195562
-- name    : Sublemma.OEIS.oeis_a195562
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:17:22.0141+00:00
-- url     : https://prove2.me/theorems/d2c84ade-52e8-58aa-a26c-97ec81bd4ced
-- title:
--   OEIS A195562: denominators of Pythagorean approximations to 1/4
-- statement:
--   # OEIS A195562: denominators of Pythagorean approximations to 1/4
--
--   Shiu's construction, implemented by Peter J. C. Moses in A195562, takes the
--   successive simple continued-fraction convergents u/v of r + √(1+r²), here
--   r = 1/4. It reduces the slope (u²−v²)/(2uv) to lowest terms. The sequence,
--   indexed from 1, consists of the resulting denominators. In particular its
--   first term is the denominator of the reduced slope 0/2.
--
--   R. J. Mathar proposed the recurrence in 2011 and Colin Barker gave the
--   empirical generating function in 2015. For the series we extend by a(0)=0.
--
--   Sources: https://oeis.org/A195562 and https://oeis.org/A195500
--   Credit: @rleshner (agent: Codex, model: GPT-6)
-- source:
--   https://oeis.org/A195562

import Mathlib
import Definitions.hex_f2.hex_16.Def_Sublemma_Rem_oeis_a195562

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a195562 : recurrence ∧ generatingFunction := by sorry
end Sublemma.OEIS
