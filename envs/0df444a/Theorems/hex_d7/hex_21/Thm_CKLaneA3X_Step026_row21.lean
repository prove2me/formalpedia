-- Prove2me | Theorems.hex_d7.hex_21.Thm_CKLaneA3X_Step026_row21
-- name    : CKLaneA3X.Step026.row21
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T01:28:55.160199+00:00
-- url     : https://prove2.me/theorems/d7213255-593d-4f0f-b8cb-2d05f25af817
-- title:
--   The complete A3X product row 21 matches its certificate
-- statement:
--   The complete sparse product row 21 equals the stored D_mInner row, including every sparse key and all Laurent lists. It combines 12 proved two-slot block theorems with the proved sparse-key reconstruction. Other polynomial rows and the analytic validity statement remain separate.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneA3X/Step026.lean#L15

import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Definitions.hex_ce.hex_26.Def_A3X_numeric_core
import Definitions.hex_92.hex_5d.Def_A3X_Step026_data

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open CKLaneA3X

theorem CKLaneA3X.Step026.row21 : (TPoly.mulT D_m.P D_inner.P 24).getD 21 [] = D_mInner.P.getD 21 [] := by sorry
