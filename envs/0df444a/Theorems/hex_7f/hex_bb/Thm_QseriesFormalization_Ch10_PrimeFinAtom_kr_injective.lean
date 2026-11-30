-- Prove2me | Theorems.hex_7f.hex_bb.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_injective
-- name    : QseriesFormalization.Ch10.PrimeFinAtom.kr_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:53:35.99026+00:00
-- url     : https://prove2.me/theorems/7fbbe45d-2f26-5cd7-a1d6-dfb1fe6ca93a
-- title:
--   Prime Fin Atom: kr injective
-- statement:
--   The Prime Fin Atom construction uses the kr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L95-L133
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeFiniteAtoms.lean#L95-L133

import Definitions.hex_75.hex_9f.Def_QseriesFormalization_Ch10_GeometricReflection
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
import Mathlib.Tactic
import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PrimeFinAtom

theorem QseriesFormalization.Ch10.PrimeFinAtom.kr_injective {N : Nat} : Function.Injective (@kr N) := by sorry
