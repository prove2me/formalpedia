-- Prove2me | Theorems.hex_bb.hex_33.Thm_Sublemma_OEIS_oeis_a292500
-- name    : Sublemma.OEIS.oeis_a292500
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:23.723486+00:00
-- url     : https://prove2.me/theorems/bb332a5f-2b1c-5dc8-aff0-250eaa1f45aa
-- title:
--   Coefficient growth of the exponential generating expression in A292500
-- statement:
--   # Coefficient growth of the exponential generating expression in A292500
--
--   In Paul D. Hanna's ordinary generating function the logarithm is a sum
--   over r ≥ 1. A term of degree n in the r-th summand chooses an ordered
--   composition of n of length r. Each part k contributes (2k−1)^r, and the
--   summand is divided by r. Exponentiating takes ordered products of these
--   coefficients and divides by the factorial of the outer composition length.
--   The empty composition gives the constant coefficient 1.
--
--   Vaclav Kotesovec conjectured in 2020 that the 1/n² power tends to the fourth root of three.
--   Source: https://oeis.org/A292500
--   Formalization: @KoaOkano
-- source:
--   https://oeis.org/A292500

import Mathlib
import Definitions.hex_55.hex_a9.Def_Sublemma_Rem_oeis_a292500

set_option autoImplicit false

open Problem
open Filter Topology

namespace Sublemma.OEIS
theorem oeis_a292500 :
    Tendsto (fun n : ℕ => (term n)^(1/(n:ℝ)^2)) atTop (𝓝 ((3:ℝ)^((1:ℝ)/4))) := by sorry
end Sublemma.OEIS
