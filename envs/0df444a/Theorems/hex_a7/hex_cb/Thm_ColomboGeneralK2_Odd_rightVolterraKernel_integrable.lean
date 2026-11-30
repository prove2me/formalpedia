-- Prove2me | Theorems.hex_a7.hex_cb.Thm_ColomboGeneralK2_Odd_rightVolterraKernel_integrable
-- name    : ColomboGeneralK2.Odd.rightVolterraKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:38.286365+00:00
-- url     : https://prove2.me/theorems/a7cba88c-3358-5ba4-8f51-239cd52bcde0
-- title:
--   Odd: right Volterra Kernel integrable
-- statement:
--   Every scalar right Volterra column is integrable on the labelled line.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L64-L71
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L64-L71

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

theorem ColomboGeneralK2.Odd.rightVolterraKernel_integrable (q : Nat) (u x : Real) :
    Integrable (fun b : Real ↦ truncPow q (x - b) * strictStep u b) := by sorry
