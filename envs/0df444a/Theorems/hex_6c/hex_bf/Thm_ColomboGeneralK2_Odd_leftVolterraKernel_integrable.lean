-- Prove2me | Theorems.hex_6c.hex_bf.Thm_ColomboGeneralK2_Odd_leftVolterraKernel_integrable
-- name    : ColomboGeneralK2.Odd.leftVolterraKernel_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:13.711886+00:00
-- url     : https://prove2.me/theorems/6cbfa4a3-3e4b-49cf-99f9-0d8bd1d0f12f
-- title:
--   Odd: left Volterra Kernel integrable
-- statement:
--   Every scalar left Volterra column is integrable on the labelled line.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L54-L61
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L54-L61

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

theorem ColomboGeneralK2.Odd.leftVolterraKernel_integrable (q : Nat) (x s : Real) :
    Integrable (fun a : Real ↦ truncPow q (a - x) * strictStep a s) := by sorry
