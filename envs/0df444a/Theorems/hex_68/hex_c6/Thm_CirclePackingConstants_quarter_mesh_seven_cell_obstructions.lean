-- Prove2me | Theorems.hex_68.hex_c6.Thm_CirclePackingConstants_quarter_mesh_seven_cell_obstructions
-- name    : CirclePackingConstants.quarter_mesh_seven_cell_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:26:08.532239+00:00
-- url     : https://prove2.me/theorems/68c669a0-89d2-5800-ab08-c65521ed3761
-- title:
--   Forbidden seven-cell patterns in the quarter-square packing mesh
-- statement:
--   Partition $[0,3840]^2$ into a $4\times4$ array of closed cells of side $960$. Assign an integer point to each marked cell. For the coordinate differences of each pair of marked points assume
--
--   $$1536^2 < (|\Delta x|+1)^2+(|\Delta y|+1)^2.$$
--
--   The occupied cells cannot contain any of the 60 listed placements of 6 forbidden 7-cell patterns, including their translated, rotated and reflected placements. The mask uses row-major order starting at the bottom left, with the least significant bit first. These exclusions constrain how many mutually separated points can lie in one quarter of the square in the 36-circle problem.
-- source:
--   Direct integer geometric certificates for the eleven-point packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_seven_cell_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 478) ≠ 478) ∧ (((b &&& 855) ≠ 855) ∧ ((b &&& 1397) ≠ 1397))) ∧ ((((b &&& 1623) ≠ 1623) ∧ ((b &&& 1710) ≠ 1710)) ∧ (((b &&& 1831) ≠ 1831) ∧ ((b &&& 1875) ≠ 1875)))) ∧ (((((b &&& 1878) ≠ 1878) ∧ ((b &&& 1976) ≠ 1976)) ∧ (((b &&& 2231) ≠ 2231) ∧ ((b &&& 2794) ≠ 2794))) ∧ ((((b &&& 3246) ≠ 3246) ∧ ((b &&& 3662) ≠ 3662)) ∧ (((b &&& 3750) ≠ 3750) ∧ ((b &&& 3756) ≠ 3756))))) ∧ (((((b &&& 3793) ≠ 3793) ∧ (((b &&& 4383) ≠ 4383) ∧ ((b &&& 4593) ≠ 4593))) ∧ ((((b &&& 6033) ≠ 6033) ∧ ((b &&& 6513) ≠ 6513)) ∧ (((b &&& 7648) ≠ 7648) ∧ ((b &&& 7953) ≠ 7953)))) ∧ (((((b &&& 8751) ≠ 8751) ∧ ((b &&& 9295) ≠ 9295)) ∧ (((b &&& 13078) ≠ 13078) ∧ ((b &&& 13414) ≠ 13414))) ∧ ((((b &&& 13680) ≠ 13680) ∧ ((b &&& 16943) ≠ 16943)) ∧ (((b &&& 17487) ≠ 17487) ∧ ((b &&& 22352) ≠ 22352)))))) ∧ ((((((b &&& 24883) ≠ 24883) ∧ (((b &&& 25968) ≠ 25968) ∧ ((b &&& 26156) ≠ 26156))) ∧ ((((b &&& 26179) ≠ 26179) ∧ ((b &&& 26828) ≠ 26828)) ∧ (((b &&& 27360) ≠ 27360) ∧ ((b &&& 29296) ≠ 29296)))) ∧ (((((b &&& 30000) ≠ 30000) ∧ ((b &&& 30048) ≠ 30048)) ∧ (((b &&& 31616) ≠ 31616) ∧ ((b &&& 34959) ≠ 34959))) ∧ ((((b &&& 35064) ≠ 35064) ∧ ((b &&& 35304) ≠ 35304)) ∧ (((b &&& 35696) ≠ 35696) ∧ ((b &&& 36504) ≠ 36504))))) ∧ (((((b &&& 36744) ≠ 36744) ∧ (((b &&& 44704) ≠ 44704) ∧ ((b &&& 49766) ≠ 49766))) ∧ ((((b &&& 51936) ≠ 51936) ∧ ((b &&& 52358) ≠ 52358)) ∧ (((b &&& 58592) ≠ 58592) ∧ ((b &&& 60000) ≠ 60000)))) ∧ (((((b &&& 60096) ≠ 60096) ∧ ((b &&& 60688) ≠ 60688)) ∧ (((b &&& 61713) ≠ 61713) ∧ ((b &&& 61986) ≠ 61986))) ∧ ((((b &&& 61988) ≠ 61988) ∧ ((b &&& 62530) ≠ 62530)) ∧ (((b &&& 62532) ≠ 62532) ∧ ((b &&& 63624) ≠ 63624))))))) := by sorry
end CirclePackingConstants
