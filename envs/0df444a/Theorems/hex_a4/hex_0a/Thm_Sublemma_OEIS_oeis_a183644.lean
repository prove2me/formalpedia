-- Prove2me | Theorems.hex_a4.hex_0a.Thm_Sublemma_OEIS_oeis_a183644
-- name    : Sublemma.OEIS.oeis_a183644
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:57.344724+00:00
-- url     : https://prove2.me/theorems/a40a61a6-ec5c-538d-86ca-76cd21c66cb1
-- title:
--   A183644: Number of (n+1) X 2 0..4 arrays with every 2 X 2 subblock summing to 8
-- statement:
--   # A183644: Number of (n+1) X 2 0..4 arrays with every 2 X 2 subblock summing to 8
--
--   Source: https://oeis.org/A183644
--   Credit: @ivillar
--
--   Status: known result: the entry records that Colin Barker's formulas below are correct (Jianing
--   Song, Jun 12 2026: the proof is similar to the one in A183654).
--
--   R. H. Hardin's sequence (offset 1, data 85, 325, 1333, 5725, 25405, ...). An array is a map
--   x : Fin (n+1) → Fin 2 → Fin 5 (row i, column j, value in 0..4); its 2 X 2 subblocks are formed by
--   rows i, i+1, and the four entries of each must sum to 8.
--
--   Formulas of the entry (empirical recurrence, and Colin Barker, Mar 31 2018):
--   a(n) = 15*a(n-1) - 85*a(n-2) + 225*a(n-3) - 274*a(n-4) + 120*a(n-5) (stated for n ≥ 6, all indices
--   at least the offset 1, over ℤ);
--   G.f.: x*(85 - 950*x + 3683*x^2 - 5770*x^3 + 3000*x^4) / ((1 - x)*(1 - 2*x)*(1 - 3*x)*(1 - 4*x)*(1 - 5*x))
--   (of Sum_{n ≥ 1} a(n) x^n, as a power series over ℚ);
--   a(n) = 2 + 2^(2+n) + 2^(3+2*n) + 2*3^(1+n) + 5^(1+n) (n ≥ 1).
-- source:
--   https://oeis.org/A183644

import Mathlib
import Definitions.hex_80.hex_e5.Def_Sublemma_Rem_oeis_a183644

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a183644 :
    (∀ n : ℕ, 6 ≤ n → (a n : ℤ) = 15 * a (n - 1) - 85 * a (n - 2) + 225 * a (n - 3) -
      274 * a (n - 4) + 120 * a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → a n = 2 + 2 ^ (2 + n) + 2 ^ (3 + 2 * n) + 2 * 3 ^ (1 + n) + 5 ^ (1 + n)) := by sorry
end Sublemma.OEIS
