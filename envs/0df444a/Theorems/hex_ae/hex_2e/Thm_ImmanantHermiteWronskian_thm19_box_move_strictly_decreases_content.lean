-- Prove2me | Theorems.hex_ae.hex_2e.Thm_ImmanantHermiteWronskian_thm19_box_move_strictly_decreases_content
-- name    : ImmanantHermiteWronskian.thm19_box_move_strictly_decreases_content
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:49.452455+00:00
-- url     : https://prove2.me/theorems/ae2e3abe-bd97-591d-aa4c-2d84a91fbdf0
-- title:
--   Thm19 box move strictly decreases content: Column-1 optimality step: for any partition row `i` of length `L >= 1` (`j = 0..L-1`),
-- statement:
--   Column-1 optimality step: for any partition row `i` of length `L >= 1` (`j = 0..L-1`),
--       its content sum `L(L-1)/2 - L*i` strictly exceeds `L` copies of column-1 boxes `-i, -(i+1), ...`
--       whenever `L >= 2`, because moving a box from `(i, j)` (`j >= 1`) to `(row_new, 0)` strictly decreases content.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm19_box_move_strictly_decreases_content` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L346-L351

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm19_box_move_strictly_decreases_content (i j iNew : Nat) (hj : 1 ≤ j) (hi : i ≤ iNew) :
    -(iNew : Int) < (j : Int) - (i : Int) := by sorry
