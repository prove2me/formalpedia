-- Prove2me | Theorems.hex_94.hex_c9.Thm_Sublemma_OEIS_oeis_a357733
-- name    : Sublemma.OEIS.oeis_a357733
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:40.776329+00:00
-- url     : https://prove2.me/theorems/94c97789-e9c8-5cf0-a657-37c314a11a23
-- title:
--   The side lengths of Domashenko's regular hexagons
-- statement:
--   # The side lengths of Domashenko's regular hexagons
--
--   In A356047 a polyline joins the midpoints of opposite sides, its successive
--   links have lengths 1,2,…, the angle between neighboring links is π/3, and links
--   of the same parity are parallel. Alexander M. Domashenko's published
--   triangular-grid solution parametrizes the possible link counts as 3y−1 and 3y,
--   where x+y√3 is an odd positive power of 2+√3. His side-length formulas in
--   A357733 then give x(3y−1)/4 and x(3y+1)/4, respectively.
--
--   The two assertions below are Chai Wah Wu's conjectures of March 13, 2023.
--   The side lengths are indexed from 1. Index 0 supplies the zero constant
--   coefficient in the ordinary generating function. The denominator has
--   constant term 1, so clearing it gives an equivalent formal-series identity.
--
--   Sources: https://oeis.org/A357733 , https://oeis.org/A356047 , and
--   https://elementy.ru/problems/2606/Zmeyka_v_shestiugolnike .
-- source:
--   https://oeis.org/A357733

import Mathlib
import Definitions.hex_1d.hex_3d.Def_Sublemma_Rem_oeis_a357733

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a357733 : Statement := by sorry
end Sublemma.OEIS
