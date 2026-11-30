-- Prove2me | Theorems.hex_6e.hex_0b.Thm_CKLaneA3X_Step027_row16
-- name    : CKLaneA3X.Step027.row16
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T03:03:30.410226+00:00
-- url     : https://prove2.me/theorems/6e0b631e-a622-4b10-a0b2-ada9e655cd17
-- title:
--   The complete A3X square output row 16 matches its certificate
-- statement:
--   Output row 16 of the exact square of D_Us.P, truncated to 24 rows, equals the complete stored D_UsUs row. This checks every sparse key and Laurent coefficient in the row.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA3X/Step027.lean#L15

import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_d8.hex_6b.Def_A3X_Step027_data_functions

set_option maxHeartbeats 0
set_option maxRecDepth 100000
open CKLaneA3X

theorem CKLaneA3X.Step027.row16 : (TPoly.mulT D_Us.P D_Us.P 24).getD 16 [] = D_UsUs.P.getD 16 [] := by sorry
