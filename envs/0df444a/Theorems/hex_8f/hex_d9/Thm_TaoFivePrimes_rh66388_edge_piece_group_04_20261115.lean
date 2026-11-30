-- Prove2me | Theorems.hex_8f.hex_d9.Thm_TaoFivePrimes_rh66388_edge_piece_group_04_20261115
-- name    : TaoFivePrimes.rh66388_edge_piece_group_04_20261115
-- status  : Proved
-- author  : @abcdefg
-- created : 2026-11-14T19:45:55.137939+00:00
-- url     : https://prove2.me/theorems/8fd99369-4fe2-4767-a60a-0165f11a6a78
-- title:
--   Certified contour pieces 20 through 24 at height 66388
-- statement:
--   The exact finite arithmetic check succeeds for each encoded horizontal contour piece with index at least 20 and less than 25, at height 66388. This finite certificate is a component of the zero-count proof.
-- source:
--   Finite contour certificates for the Dusart Table 1 row-23 formalization; P. Dusart, Ramanujan J. 45 (2018), pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_18.hex_3b.Def_row23_rh_supp_RH66388EdgeFullCandidate

theorem TaoFivePrimes.rh66388_edge_piece_group_04_20261115 (j : ℕ) (hlo : 20 ≤ j) (hhi : j < 25) : H11K.pieceJ RH66388Edge.withBoxes j = true := by sorry
