-- Prove2me | Theorems.hex_c2.hex_40.Thm_ColomboGeneralK2_Odd_integral_labelledVolterraDet
-- name    : ColomboGeneralK2.Odd.integral_labelledVolterraDet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:14.477654+00:00
-- url     : https://prove2.me/theorems/c240df1f-6aea-5705-acad-70093da9b9f2
-- title:
--   Odd: integral labelled Volterra Det
-- statement:
--   Full labelled Fubini identity on the product of the two labelled tuple
--   spaces.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L448-L471
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L448-L471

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

theorem ColomboGeneralK2.Odd.integral_labelledVolterraDet {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    (∫ z : (Fin m → Real) × (Fin m → Real),
        labelledVolterraDet q x s u z.1 z.2
        ∂((tupleVolume m).prod (tupleVolume m))) =
      ((q + 1 : Real)⁻¹) ^ (2 * m) * splitDet (q + 1) x s u := by sorry
