-- Prove2me | Theorems.hex_a4.hex_97.Thm_QseriesFormalization_Ch10_mem_L_iff_lambdaOf_ne_one_of_windowComp_zmod5
-- name    : QseriesFormalization.Ch10.mem_L_iff_lambdaOf_ne_one_of_windowComp_zmod5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:34:30.127688+00:00
-- url     : https://prove2.me/theorems/a4974d41-5d1e-5fc5-91d6-492e0d261231
-- title:
--   Ch10: mem L iff lambda Of ne one of window Comp zmod5
-- statement:
--   With the ramified mod-five sign fixed, the affine lattice condition is
--   exactly the two good mod-two discrete-log classes.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L133-L163
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean#L133-L163

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.mem_L_iff_lambdaOf_ne_one_of_windowComp_zmod5
    (x : PhiInt) (hx : toF4 x ≠ (0, 0))
    (h5 : ((windowComp x : Int) : ZMod 5) = 1) :
    InL x ↔ lambdaOf x ≠ 1 := by sorry
