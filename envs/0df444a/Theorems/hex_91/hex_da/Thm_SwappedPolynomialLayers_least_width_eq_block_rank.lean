-- Prove2me | Theorems.hex_91.hex_da.Thm_SwappedPolynomialLayers_least_width_eq_block_rank
-- name    : SwappedPolynomialLayers.least_width_eq_block_rank
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:19:37.189946+00:00
-- url     : https://prove2.me/theorems/91da0a40-87f1-5a44-9cdc-1034fd39df26
-- title:
--   The least intermediate width for swapping two explicit polynomial matrix layers is a matrix rank
-- statement:
--   Let A(x) and B(y) be finite polynomial matrix layers over a field. Keep the original output rows and columns fixed. Among all reversed products P(y)Q(x) with exactly the same bivariate coefficients, the least intermediate width equals the rank of the matrix with entries (A_i B_j) at row (j,r) and column (i,c). Width zero is allowed for the zero product. This includes the binary field.
-- source:
--   Formalized research result, inventory entry P06-05.

import Definitions.hex_b9.hex_74.Def_B66P0605
open SwappedPolynomialLayers

theorem SwappedPolynomialLayers.least_width_eq_block_rank {F : Type} [Field F] {nx ny rows mid cols : Nat} (A : Fin nx → Matrix (Fin rows) (Fin mid) F) (B : Fin ny → Matrix (Fin mid) (Fin cols) F) : IsLeast {w : Nat | SwappedPolynomialLayers.fits A B w} (SwappedPolynomialLayers.flattened A B).rank := by sorry
