-- Prove2me | Theorems.hex_5f.hex_14.Thm_Sublemma_OEIS_oeis_a228767
-- name    : Sublemma.OEIS.oeis_a228767
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:17.758623+00:00
-- url     : https://prove2.me/theorems/5f140b21-e2a1-5cad-bebf-54347890bb9e
-- title:
--   Odd-indexed terms of the Bernoulli-polynomial transform in OEIS A228767
-- statement:
--   # Odd-indexed terms of the Bernoulli-polynomial transform in OEIS A228767
--
--   Source: https://oeis.org/A228767
--   Credit: @etaubman
--
--   The input is Michel Marcus's Bernoulli-polynomial formula in the source entry.
--   The inverse binomial transform is taken over the rationals. The sequence picks
--   indices 1, 3, 5, ... and its ordinary generating series has constant term zero.
--   Both proposed formulas were recorded by Bruno Berselli in September 2013.
-- source:
--   https://oeis.org/A228767

import Mathlib
import Definitions.hex_9b.hex_06.Def_Sublemma_Rem_oeis_a228767

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a228767 : term 1 = -2 ∧ (∀ k : ℕ,
    term (k+2) = (8 + 4^(k+2)) * (1 - 2*((k:ℚ)+2)) / 8) ∧
    (1-X)^2 * (1-4*X)^2 * mk term =
      (-X * (2 - 11*X + 21*X^2 - 2*X^3 + 8*X^4) : PowerSeries ℚ) := by sorry
end Sublemma.OEIS
