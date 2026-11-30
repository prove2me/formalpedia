-- Prove2me | Theorems.hex_86.hex_cb.Thm_QseriesFormalization_Ch10_PrimeFinAtom_sameWindowSign
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.sameWindowSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:37.312589+00:00
-- url     : https://prove2.me/theorems/86cb4c0d-bf6b-58c5-b140-64d4a86ed82d
-- title:
--   Prime Fin Atom: same Window Sign
-- statement:
--   The Prime Fin Atom construction uses the same Window Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L65-L67
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L65-L67

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Theorems.hex_38.hex_ab.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_sameWindowSign

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom

theorem QseriesFormalization.Ch10.PrimeFinAtom.sameWindowSign {N : Nat} (a : PrimeFinAtom N) :
    SameWindowSign a.beta := by sorry
