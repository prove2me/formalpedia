-- Prove2me | Theorems.hex_a3.hex_09.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_eq_s_iff
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_eq_s_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:36:32.57562+00:00
-- url     : https://prove2.me/theorems/a3092a57-a670-5c9c-a70d-671700573812
-- title:
--   Two Fan Data: open Knot eq s iff
-- statement:
--   The Two Fan Data construction uses the open Knot eq s iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L651-L669
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L651-L669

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

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_eq_s_iff {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    (q : Fin (4 * m - 2)) :
    D.openKnot q = D.s j ↔ q = D.mergeOpenIndex (D.alpha j) := by sorry
