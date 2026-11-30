-- Prove2me | Theorems.hex_60.hex_bf.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w003_s005_005
-- name    : HlawkaSchatten.DiagonalBelow16.real_three_w003_s005_005
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T00:35:55.916811+00:00
-- url     : https://prove2.me/theorems/60bfe949-fbcd-4a3b-a79b-efb1fa96b4a2
-- title:
--   Sharp real three-dimensional Hlawka bound for 8189/512 <= p <= 4095/256
-- statement:
--   For every real exponent $8189/512\le p\le 4095/256$, the sharp cyclic Hlawka constant $K_p$ satisfies
--   $$\|x\|_p+\|y\|_p+\|z\|_p-\|x+y+z\|_p\le K_p\bigl(2\|x\|_p+2\|y\|_p+2\|z\|_p-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p\bigr)$$
--   for all $x,y,z\in\mathbb R^3$. Here $K_p$ is the original cyclicConstant defined in the parent cutoff-16 mission. This complete small interval is separated from the larger interval solely to fit the platform verification time limit. It makes no claim about other exponents.
-- source:
--   Below-16 extension of the sharp diagonal Hlawka bound. Reuses the proved orientation and curvature criteria from the cutoff-16 mission, together with the separately proved coarse localization for this exponent window. The new finite scalar, total-norm barrier, contraction, and curvature comparisons are supplied explicitly. Subinterval 5 through 5, separated to fit the platform 300-second verification limit.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalBelow16.real_three_w003_s005_005 :
    ∀ p : ℝ, (8189/512 : ℝ) ≤ p → p ≤ (4095/256 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
