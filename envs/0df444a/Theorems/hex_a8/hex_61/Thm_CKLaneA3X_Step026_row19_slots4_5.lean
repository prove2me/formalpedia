-- Prove2me | Theorems.hex_a8.hex_61.Thm_CKLaneA3X_Step026_row19_slots4_5
-- name    : CKLaneA3X.Step026.row19_slots4_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T01:20:43.899307+00:00
-- url     : https://prove2.me/theorems/a861e47d-8580-4a0a-8a88-f40d40dc4913
-- title:
--   A3X output row 19, slots 4 and 5 Laurent blocks
-- statement:
--   The complete Laurent lists at sparse-list slots 4 and 5 of product output row 19 agree with the exact stored D_mInner lists. The stored pair contains 22 Laurent monomials, with sigma exponents 4 and 5. Product sparse-key equality and other slots remain separate obligations.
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

theorem CKLaneA3X.Step026.row19_slots4_5 (i : Fin 2) : (((TPoly.mulT D_m.P D_inner.P 24).getD 19 []).getD (4 + i.val) (0, [])).2 = ((D_mInner.P.getD 19 []).getD (4 + i.val) (0, [])).2 := by sorry
