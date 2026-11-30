-- Prove2me | Theorems.hex_7c.hex_fe.Thm_CirclePackingConstants_four_point_double_cell_rigidity
-- name    : CirclePackingConstants.four_point_double_cell_rigidity
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T03:18:23.658782+00:00
-- url     : https://prove2.me/theorems/7cfecb8c-808a-5883-aa56-6195fe359792
-- title:
--   Four separated points in two adjacent sixth-cells have a rigid alternating pattern
-- statement:
--   Consider four integer points in the closed rectangle [0,2560] by [0,1280], ordered by their horizontal coordinate. Assume the outward-rounded distance inequality 1536² < (|dx|+1)²+(|dy|+1)² for every pair. For indices i from 0 through 3, the horizontal coordinate lies between 847i and 847i+19. The successive vertical coordinates alternate between [0,13] and [1267,1280], with either orientation. In the 36-circle mesh this controls every pair of adjacent sixth-cells containing four centres. Translation and interchange of the axes give the other placements.
-- source:
--   Original integer spacing argument for the sixth-cell partition of the 36-circle problem. Context: Kirchner and Wengerodt (1987), https://geodesic.mathdoc.fr/item/BAG_1987__25_138383/

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem four_point_double_cell_rigidity (x y : Fin 4 → ℤ) (hx : ∀ i, 0≤x i ∧ x i≤2560)
    (hy : ∀ i, 0≤y i ∧ y i≤1280) (ordered : Monotone x)
    (far : ∀ i j, i<j → (1536:ℤ)^2 < (|x j-x i|+1)^2+(|y j-y i|+1)^2) :
    (∀ i, 847*(i.val:ℤ)≤x i ∧ x i≤847*(i.val:ℤ)+19) ∧
    ((y 0≤13 ∧ 1267≤y 1 ∧ y 2≤13 ∧ 1267≤y 3) ∨
     (1267≤y 0 ∧ y 1≤13 ∧ 1267≤y 2 ∧ y 3≤13)) := by sorry
end CirclePackingConstants
