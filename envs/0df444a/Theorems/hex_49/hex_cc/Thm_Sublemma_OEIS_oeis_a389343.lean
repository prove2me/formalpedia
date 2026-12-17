-- Prove2me | Theorems.hex_49.hex_cc.Thm_Sublemma_OEIS_oeis_a389343
-- name    : Sublemma.OEIS.oeis_a389343
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:06:40.074786+00:00
-- url     : https://prove2.me/theorems/49cced98-4ad3-5209-a13c-c47dbe46fb2b
-- title:
--   OEIS A389343
-- statement:
--   # OEIS A389343
--
--   Source: https://oeis.org/A389343 (Thomas Hutton)
--
--   A colored partition is specified by the multiplicity of each size and color.
--   At degree n, only sizes and multiplicities at most n contribute to the
--   formal products. We take coefficients over the complex numbers.
-- source:
--   https://oeis.org/A389343 (Thomas Hutton)

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib
import Definitions.hex_24.hex_cb.Def_Sublemma_Rem_oeis_a389343

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a389343 : ∀ n : ℕ,
    (a n : ℂ) = (1 / 3 : ℂ) * PowerSeries.coeff n
      ((∏ j ∈ Finset.range n, ((1 - (PowerSeries.X : PowerSeries ℂ) ^ (j + 1))⁻¹) ^ 3) +
       2 * (∏ j ∈ Finset.range n, (1 - (PowerSeries.X : PowerSeries ℂ) ^ (3 * (j + 1)))⁻¹)) := by sorry
end Sublemma.OEIS
