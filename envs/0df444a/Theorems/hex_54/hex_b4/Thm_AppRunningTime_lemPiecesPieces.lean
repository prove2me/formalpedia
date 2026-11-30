-- Prove2me | Theorems.hex_54.hex_b4.Thm_AppRunningTime_lemPiecesPieces
-- name    : AppRunningTime.lemPiecesPieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T01:10:25.152961+00:00
-- url     : https://prove2.me/theorems/54b4626c-1406-4f76-abb1-81275f2fb3dc
-- title:
--   App Running Time: lem Pieces Pieces
-- statement:
--   The sentences after the definition of pieces, as stated in
--   `PiecesFromEightSquaresStatement.lean`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesFromEightSquares/LemPieces.lean#L86-L90
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/PiecesFromEightSquares/LemPieces.lean#L86-L90

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_ff.hex_07.Def_PiecesFromEightSquaresStatement
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_06.hex_bd.Def_ClauseBoundStatement
import Definitions.hex_d0.hex_38.Def_Eight_SecCrossing_LemPieces
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_38.hex_13.Def_Eight_App_Pieces
import Definitions.hex_b0.hex_0c.Def_Eight_App_Rate
import Definitions.hex_87.hex_28.Def_PiecesFromEightSquares_LemPieces
set_option autoImplicit false
section
section
open AppRunningTime
open Eight GeneralPieces

theorem AppRunningTime.lemPiecesPieces : LemPiecesPieces := by sorry
