-- Prove2me | Theorems.hex_c7.hex_82.Thm_QseriesFormalization_Ch10_conjAtom_cones_iff
-- name    : QseriesFormalization.Ch10.conjAtom_cones_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:36:27.409157+00:00
-- url     : https://prove2.me/theorems/c7829381-af1a-5546-ae2d-f4af994359ac
-- title:
--   Ch10: conj Atom cones iff
-- statement:
--   The Ch10 construction uses the conj Atom cones iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L45-L47
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L45-L47

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.conjAtom_cones_iff (k t : Int) :
    InCones k (2 * t) ↔ InCones t (2 * k) := by sorry
