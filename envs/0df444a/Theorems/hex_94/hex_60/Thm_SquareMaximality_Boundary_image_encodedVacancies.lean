-- Prove2me | Theorems.hex_94.hex_60.Thm_SquareMaximality_Boundary_image_encodedVacancies
-- name    : SquareMaximality.Boundary.image_encodedVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:42.240255+00:00
-- url     : https://prove2.me/theorems/9460d524-f18c-5aca-8e8c-474736603ea3
-- title:
--   Boundary: image encoded Vacancies
-- statement:
--   The image of the encoded vacancies is literally the integer-lattice set
--   difference in the normalized rectangle.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L50-L78
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L50-L78

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.image_encodedVacancies (R S : ℕ) (A : Finset Point) :
    (encodedVacancies R S A).image ofNatPoint =
      rectangle 0 0 (R + 1) (S + 1) \ A := by sorry
