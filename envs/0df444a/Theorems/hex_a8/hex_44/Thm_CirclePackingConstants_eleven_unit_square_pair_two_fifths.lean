-- Prove2me | Theorems.hex_a8.hex_44.Thm_CirclePackingConstants_eleven_unit_square_pair_two_fifths
-- name    : CirclePackingConstants.eleven_unit_square_pair_two_fifths
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:03:23.339253+00:00
-- url     : https://prove2.me/theorems/a844e0ee-18ac-5315-b282-fbbcdc06ce9b
-- title:
--   Eleven points in the unit square have a pair at distance at most two fifths
-- statement:
--   For any eleven labelled points in the closed unit square, two distinct labels have squared Euclidean distance at most $4/25$, hence distance at most $2/5$.
--
--   After scaling by one half this bounds the number of mutually separated centres in one quarter of the 36-point square. The certificate rounds into integer boxes, uses geometric exclusions up to symmetry, and checks the possible occupied subsets of a $4\times4$ array. The rational bound is weaker than the optimal eleven-point separation reported by Peikert and collaborators.
-- source:
--   Original integer certificate. For the sharper classical eleven-point result see R. Peikert (1994), https://doi.org/10.5169/seals-45416

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem eleven_unit_square_pair_two_fifths (p : Fin 11 → CirclePackingConstants.Point)
    (box : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ CirclePackingConstants.sqDist (p i) (p j) ≤ 4/25 := by sorry
end CirclePackingConstants
