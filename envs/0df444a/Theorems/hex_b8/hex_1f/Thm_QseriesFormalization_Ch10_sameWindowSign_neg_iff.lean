-- Prove2me | Theorems.hex_b8.hex_1f.Thm_QseriesFormalization_Ch10_sameWindowSign_neg_iff
-- name    : QseriesFormalization.Ch10.sameWindowSign_neg_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:53:42.026231+00:00
-- url     : https://prove2.me/theorems/b81fad3f-9350-5e31-91c7-65417f9a8af7
-- title:
--   Ch10: same Window Sign neg iff
-- statement:
--   The Ch10 construction uses the same Window Sign neg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L27-L34
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SectorNormalization.lean#L27-L34

import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Mathlib.Tactic
import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.sameWindowSign_neg_iff (x : PhiInt) :
    SameWindowSign (-x) ↔ SameWindowSign x := by sorry
