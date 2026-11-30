-- Prove2me | Theorems.hex_7b.hex_7e.Thm_CKLaneA3X_Step026_row19_slots12_13
-- name    : CKLaneA3X.Step026.row19_slots12_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-25T01:21:18.712664+00:00
-- url     : https://prove2.me/theorems/7b7eb4c2-3af4-4ce6-864d-64d27032025a
-- title:
--   A3X output row 19, slots 12 and 13 Laurent blocks
-- statement:
--   The complete Laurent lists at sparse-list slots 12 and 13 of product output row 19 agree with the exact stored D_mInner lists. The stored pair contains 22 Laurent monomials, with sigma exponents 12 and 13. Product sparse-key equality and other slots remain separate obligations.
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

theorem CKLaneA3X.Step026.row19_slots12_13 (i : Fin 2) : (((TPoly.mulT D_m.P D_inner.P 24).getD 19 []).getD (12 + i.val) (0, [])).2 = ((D_mInner.P.getD 19 []).getD (12 + i.val) (0, [])).2 := by sorry
