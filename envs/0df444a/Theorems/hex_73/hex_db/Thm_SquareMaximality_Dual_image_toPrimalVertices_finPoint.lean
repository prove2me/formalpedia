-- Prove2me | Theorems.hex_73.hex_db.Thm_SquareMaximality_Dual_image_toPrimalVertices_finPoint
-- name    : SquareMaximality.Dual.image_toPrimalVertices_finPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:31.810886+00:00
-- url     : https://prove2.me/theorems/73db015d-a8ef-5a21-81c2-efc50df60186
-- title:
--   Dual: image to Primal Vertices fin Point
-- statement:
--   The Dual construction uses the image to Primal Vertices fin Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L68-L83
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Encoding.lean#L68-L83

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.image_toPrimalVertices_finPoint
    (R S : ℕ) (V : Finset Boundary.LatticePoint)
    (hV : V ⊆ Boundary.grid R S) :
    (toPrimalVertices R S V hV).image finPoint = V := by sorry
