-- Prove2me | Theorems.hex_b0.hex_a0.Thm_CirclePackingConstants_quarter_mesh_six_cell_obstructions
-- name    : CirclePackingConstants.quarter_mesh_six_cell_obstructions
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:05:37.25567+00:00
-- url     : https://prove2.me/theorems/b0a0fba5-e4ac-4022-8eae-ecc9c496249b
-- title:
--   Forbidden six-cell patterns in the quarter-square packing mesh
-- statement:
--   Partition $[0,3840]^2$ into a $4\times4$ array of closed cells of side $960$. Assign an integer point to each marked cell. For the coordinate differences of each pair of marked points assume
--
--   $$1536^2 < (|\Delta x|+1)^2+(|\Delta y|+1)^2.$$
--
--   The occupied cells cannot contain any of the 54 listed placements of 5 forbidden 6-cell patterns, including their translated, rotated and reflected placements. The mask uses row-major order starting at the bottom left, with the least significant bit first. These exclusions constrain how many mutually separated points can lie in one quarter of the square in the 36-circle problem.
-- source:
--   Direct integer geometric certificates for the eleven-point packing bound.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem quarter_mesh_six_cell_obstructions (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 63) ≠ 63) ∧ (((b &&& 111) ≠ 111) ∧ ((b &&& 126) ≠ 126))) ∧ (((b &&& 207) ≠ 207) ∧ (((b &&& 231) ≠ 231) ∧ ((b &&& 243) ≠ 243)))) ∧ ((((b &&& 246) ≠ 246) ∧ (((b &&& 252) ≠ 252) ∧ ((b &&& 1008) ≠ 1008))) ∧ ((((b &&& 1776) ≠ 1776) ∧ ((b &&& 2016) ≠ 2016)) ∧ (((b &&& 3312) ≠ 3312) ∧ ((b &&& 3696) ≠ 3696))))) ∧ (((((b &&& 3888) ≠ 3888) ∧ (((b &&& 3936) ≠ 3936) ∧ ((b &&& 4032) ≠ 4032))) ∧ ((((b &&& 4403) ≠ 4403) ∧ ((b &&& 4913) ≠ 4913)) ∧ (((b &&& 4914) ≠ 4914) ∧ ((b &&& 5348) ≠ 5348)))) ∧ ((((b &&& 8755) ≠ 8755) ∧ (((b &&& 8806) ≠ 8806) ∧ ((b &&& 9009) ≠ 9009))) ∧ ((((b &&& 9010) ≠ 9010) ∧ ((b &&& 9156) ≠ 9156)) ∧ (((b &&& 9826) ≠ 9826) ∧ ((b &&& 9828) ≠ 9828)))))) ∧ ((((((b &&& 10024) ≠ 10024) ∧ (((b &&& 13073) ≠ 13073) ∧ ((b &&& 13090) ≠ 13090))) ∧ (((b &&& 16128) ≠ 16128) ∧ (((b &&& 17510) ≠ 17510) ∧ ((b &&& 17612) ≠ 17612)))) ∧ ((((b &&& 18018) ≠ 18018) ∧ (((b &&& 18020) ≠ 18020) ∧ ((b &&& 19506) ≠ 19506))) ∧ ((((b &&& 19652) ≠ 19652) ∧ ((b &&& 19656) ≠ 19656)) ∧ (((b &&& 20033) ≠ 20033) ∧ ((b &&& 26146) ≠ 26146))))) ∧ (((((b &&& 26180) ≠ 26180) ∧ (((b &&& 28416) ≠ 28416) ∧ ((b &&& 32256) ≠ 32256))) ∧ ((((b &&& 33394) ≠ 33394) ∧ ((b &&& 35020) ≠ 35020)) ∧ (((b &&& 36036) ≠ 36036) ∧ ((b &&& 36040) ≠ 36040)))) ∧ ((((b &&& 52292) ≠ 52292) ∧ (((b &&& 52360) ≠ 52360) ∧ ((b &&& 52992) ≠ 52992))) ∧ ((((b &&& 59136) ≠ 59136) ∧ ((b &&& 62208) ≠ 62208)) ∧ (((b &&& 62976) ≠ 62976) ∧ ((b &&& 64512) ≠ 64512))))))) := by sorry
end CirclePackingConstants
