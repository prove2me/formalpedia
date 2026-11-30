-- Prove2me | Theorems.hex_8f.hex_c8.Thm_CKLaneA3X_Step026_row21_slots4_5
-- name    : CKLaneA3X.Step026.row21_slots4_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T01:23:00.227763+00:00
-- url     : https://prove2.me/theorems/8fc81c1a-abdb-4adf-9498-7905bf061d53
-- title:
--   A3X output row 21, slots 4 and 5 Laurent blocks
-- statement:
--   The complete Laurent lists at sparse-list slots 4 and 5 of product output row 21 agree with the exact stored D_mInner lists. The stored pair contains 24 Laurent monomials, with sigma exponents 4 and 5. Product sparse-key equality and other slots remain separate obligations.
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

theorem CKLaneA3X.Step026.row21_slots4_5 (i : Fin 2) : (((TPoly.mulT D_m.P D_inner.P 24).getD 21 []).getD (4 + i.val) (0, [])).2 = ((D_mInner.P.getD 21 []).getD (4 + i.val) (0, [])).2 := by sorry
