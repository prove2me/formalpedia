-- Prove2me | Theorems.hex_c0.hex_47.Thm_CirclePackingConstants_centered_stripe_certificate_implies_close_pair
-- name    : CirclePackingConstants.centered_stripe_certificate_implies_close_pair
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:30:43.833856+00:00
-- url     : https://prove2.me/theorems/c047082e-c786-5ccc-888e-8aefd4acfe75
-- title:
--   Centered stripe localization implies a close pair among 36 points
-- statement:
--   Suppose there is a positive resolution for the centered stripe localization predicate. Then every family of 36 points in the unit square contains two distinct labels with Euclidean distance at most $1/5$. The statement gives a sufficient finite certificate for the $r_{36}\le 1/12$ part of the [circle-packing mission](https://prove2.me/missions/Circle_packing_in_a_square%3A_exact_constants).
-- source:
--   Reduction for https://prove2.me/theorems/147bdcc6-cfea-4ca8-99dc-9cfc2e63bded

import Mathlib
import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Definitions.hex_6c.hex_b6.Def_CirclePacking36CenteredStripes
open CirclePackingConstants

theorem CirclePackingConstants.centered_stripe_certificate_implies_close_pair     (hcert : ∃ m : ℕ, 0 < m ∧ CirclePacking36CenteredStripes.localizesAt m)
    (p : Fin 36 → Point)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ sqDist (p i) (p j) ≤ (1 : ℝ) / 25 := by sorry
