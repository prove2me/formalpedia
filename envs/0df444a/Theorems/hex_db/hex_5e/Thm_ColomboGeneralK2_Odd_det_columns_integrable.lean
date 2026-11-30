-- Prove2me | Theorems.hex_db.hex_5e.Thm_ColomboGeneralK2_Odd_det_columns_integrable
-- name    : ColomboGeneralK2.Odd.det_columns_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:40.40211+00:00
-- url     : https://prove2.me/theorems/db5ec150-1534-55d8-a194-4d289c435149
-- title:
--   Odd: det columns integrable
-- statement:
--   A determinant whose labelled columns are independently integrable is
--   itself integrable on the finite product.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L139-L154
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L139-L154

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

theorem ColomboGeneralK2.Odd.det_columns_integrable {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → n → Real → Real)
    (hf : ∀ i j, Integrable (f i j)) :
    Integrable
      (fun z : n → Real ↦ Matrix.det (fun i j ↦ f i j (z j)))
      (Measure.pi fun _ : n ↦ (volume : Measure Real)) := by sorry
