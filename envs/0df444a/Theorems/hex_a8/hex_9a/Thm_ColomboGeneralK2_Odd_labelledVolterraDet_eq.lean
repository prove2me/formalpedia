-- Prove2me | Theorems.hex_a8.hex_9a.Thm_ColomboGeneralK2_Odd_labelledVolterraDet_eq
-- name    : ColomboGeneralK2.Odd.labelledVolterraDet_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:15.293451+00:00
-- url     : https://prove2.me/theorems/a89ac8c3-f4b2-5767-acd8-58dbfd6e2699
-- title:
--   Odd: labelled Volterra Det eq
-- statement:
--   Before antisymmetrization, the determinant is the lower-degree split
--   determinant times the two products of labelled scalar steps.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L475-L499
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L475-L499

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.labelledVolterraDet_eq {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u a b : Fin m → Real) :
    labelledVolterraDet q x s u a b =
      splitDet q x a b *
        (∏ j, strictStep (a j) (s j)) *
        ∏ j, strictStep (u j) (b j) := by sorry
