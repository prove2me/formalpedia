-- Prove2me | Theorems.hex_7e.hex_e8.Thm_SquareMaximality_Dual_squareGridIndex_injective
-- name    : SquareMaximality.Dual.squareGridIndex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:15.618209+00:00
-- url     : https://prove2.me/theorems/7ee843ce-e920-5655-b077-d836abea1520
-- title:
--   Dual: square Grid Index injective
-- statement:
--   Distinct grid vertices have distinct words-on-a-page indices.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L143-L151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L143-L151

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGridIndex_injective {n : ℕ} :
    Function.Injective (squareGridIndex (n := n)) := by sorry
