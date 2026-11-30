-- Prove2me | Theorems.hex_64.hex_bf.Thm_ColomboGeneralK2_Odd_truncPow_succ_right_volterra
-- name    : ColomboGeneralK2.Odd.truncPow_succ_right_volterra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:39.610869+00:00
-- url     : https://prove2.me/theorems/64bfa262-b02c-5176-a76d-3e0181046ae0
-- title:
--   Odd: trunc Pow succ right volterra
-- statement:
--   Scalar right Volterra identity, with the paper's exact factor `q+1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L105-L133
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L105-L133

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

theorem ColomboGeneralK2.Odd.truncPow_succ_right_volterra (q : Nat) (x u : Real) :
    truncPow (q + 1) (x - u) =
      (q + 1 : Real) *
        ∫ b : Real, truncPow q (x - b) * strictStep u b := by sorry
