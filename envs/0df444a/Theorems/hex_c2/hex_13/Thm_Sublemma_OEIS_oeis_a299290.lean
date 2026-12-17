-- Prove2me | Theorems.hex_c2.hex_13.Thm_Sublemma_OEIS_oeis_a299290
-- name    : Sublemma.OEIS.oeis_a299290
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:24.166677+00:00
-- url     : https://prove2.me/theorems/c2134865-47f7-53e1-98c2-67069434e29a
-- title:
--   Balls in the tsi net, OEIS A299290
-- statement:
--   # Balls in the tsi net, OEIS A299290
--
--   Sources: https://oeis.org/A299290, https://oeis.org/A299289, and
--   https://rcsr.net/nets/tsi. Submitted by @VestigeClub.
--
--   The two vertex types in the RCSR translational cell have square horizontal
--   layers. The four type-1 to type-2 translation labels are (-1,0,0),
--   (0,-1,1), (0,0,0), (0,0,1). Taking horizontal coordinates (-x,y) and
--   layer -2z (type 1) or -2z+1 (type 2) gives alternating prism slabs.
--   The exact graph-distance shell decomposition for this model is given at
--   https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/StatisticalMechanics/TsiCoordinationSequence.html.
--
--   At positive radius r the central layer has 4r vertices, the two
--   interior layers of absolute height h each have 4r-2h vertices, and each
--   extreme layer is a rectangle of sides floor(r/2)+1 and floor((r+1)/2)+1.
--   This gives A299289 independently of the formulas claimed for the partial
--   sums. Radius zero consists of the origin alone. The generating function
--   is stated as an equality of formal power series with its denominator
--   cleared. The proof checks the first six partial sums.
-- source:
--   https://oeis.org/A299290

import Mathlib
import Definitions.hex_ff.hex_b8.Def_Sublemma_Rem_oeis_a299290

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a299290 :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, Even n → a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, Odd n → a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 4 < n → a n = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) +
      3 * a (n - 4) - a (n - 5)) := by sorry
end Sublemma.OEIS
