-- Prove2me | Theorems.hex_67.hex_f4.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w002_s002_002
-- name    : HlawkaSchatten.DiagonalBelow16.real_three_w002_s002_002
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T00:35:42.608987+00:00
-- url     : https://prove2.me/theorems/67f47309-7118-4c37-918c-6549733c3e0b
-- title:
--   Sharp real three-dimensional Hlawka bound for 4089/256 <= p <= 8179/512
-- statement:
--   For every real exponent $4089/256\le p\le 8179/512$, the sharp cyclic Hlawka constant $K_p$ satisfies
--   $$\|x\|_p+\|y\|_p+\|z\|_p-\|x+y+z\|_p\le K_p\bigl(2\|x\|_p+2\|y\|_p+2\|z\|_p-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p\bigr)$$
--   for all $x,y,z\in\mathbb R^3$. Here $K_p$ is the original cyclicConstant defined in the parent cutoff-16 mission. This complete small interval is separated from the larger interval solely to fit the platform verification time limit. It makes no claim about other exponents.
-- source:
--   Below-16 extension of the sharp diagonal Hlawka bound. Reuses the proved orientation and curvature criteria from the cutoff-16 mission, together with the separately proved coarse localization for this exponent window. The new finite scalar, total-norm barrier, contraction, and curvature comparisons are supplied explicitly. Subinterval 2 through 2, separated to fit the platform 300-second verification limit.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalBelow16.real_three_w002_s002_002 :
    ∀ p : ℝ, (4089/256 : ℝ) ≤ p → p ≤ (8179/512 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
