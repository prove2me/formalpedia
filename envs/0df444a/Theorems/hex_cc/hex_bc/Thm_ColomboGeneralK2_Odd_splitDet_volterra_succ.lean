-- Prove2me | Theorems.hex_cc.hex_bc.Thm_ColomboGeneralK2_Odd_splitDet_volterra_succ
-- name    : ColomboGeneralK2.Odd.splitDet_volterra_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:26.337311+00:00
-- url     : https://prove2.me/theorems/ccbc8137-7e7a-5edc-b4f1-8a178b6fb64e
-- title:
--   Odd: split Det volterra succ
-- statement:
--   Exact arbitrary-size Volterra recurrence in successor form.  The
--   coefficient is exactly `(q+1)^(2m)` and there is no factorial.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L864-L882
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L864-L882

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

theorem ColomboGeneralK2.Odd.splitDet_volterra_succ {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    splitDet (q + 1) x s u =
      (q + 1 : Real) ^ (2 * m) *
        ∫ z in orderedChamber m ×ˢ orderedChamber m,
          volterraIntegrand q x s u z
          ∂((tupleVolume m).prod (tupleVolume m)) := by sorry
