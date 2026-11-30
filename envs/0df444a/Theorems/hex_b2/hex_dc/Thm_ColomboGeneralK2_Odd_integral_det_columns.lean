-- Prove2me | Theorems.hex_b2.hex_dc.Thm_ColomboGeneralK2_Odd_integral_det_columns
-- name    : ColomboGeneralK2.Odd.integral_det_columns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:49.357292+00:00
-- url     : https://prove2.me/theorems/b2dcf5f5-9d67-5db9-82a1-80fac2ac637c
-- title:
--   Odd: integral det columns
-- statement:
--   Columnwise Fubini for a square determinant.  Expanding by Leibniz and
--   using finite-product Fubini leaves the determinant of the scalar integrals.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L158-L191
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L158-L191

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

theorem ColomboGeneralK2.Odd.integral_det_columns {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → n → Real → Real)
    (hf : ∀ i j, Integrable (f i j)) :
    (∫ z : n → Real,
        Matrix.det (fun i j ↦ f i j (z j))
        ∂(Measure.pi fun _ : n ↦ (volume : Measure Real))) =
      Matrix.det (fun i j ↦ ∫ t : Real, f i j t) := by sorry
