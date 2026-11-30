-- Prove2me | Theorems.hex_b4.hex_73.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mono
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:22.897069+00:00
-- url     : https://prove2.me/theorems/b473239f-f654-490e-b92f-b6b19d0b19c8
-- title:
--   Two Fan Data: open Knot mono
-- statement:
--   The open knot vector is nondecreasing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L604-L649
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L604-L649

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_mono {m : Nat} (D : TwoFanData m) : Monotone D.openKnot := by sorry
