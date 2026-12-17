-- Prove2me | Theorems.hex_8a.hex_4d.Thm_Sublemma_OEIS_oeis_a289914
-- name    : Sublemma.OEIS.oeis_a289914
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:12.884875+00:00
-- url     : https://prove2.me/theorems/8a4dc53f-7271-59a5-acaf-5a6c209b40e4
-- title:
--   Increasing coefficients in Kimberling's reciprocal series
-- statement:
--   # Increasing coefficients in Kimberling's reciprocal series
--
--   For each index k the denominator coefficient is (-1)^k times the nearest integer to
--   (k+1) times the specified slope. Its constant coefficient is one.
--   Clark Kimberling asks whether the coefficients of its reciprocal increase
--   strictly, starting at index zero. Source: https://oeis.org/A289914
--   Formalization: @KoaOkano
-- source:
--   https://oeis.org/A289914

import Mathlib
import Definitions.hex_e8.hex_65.Def_Sublemma_Rem_oeis_a289914

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a289914 : StrictMono (a ((7 : ℝ) / 5)) := by sorry
end Sublemma.OEIS
