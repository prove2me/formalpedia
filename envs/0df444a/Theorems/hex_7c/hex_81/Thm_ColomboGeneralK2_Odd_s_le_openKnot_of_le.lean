-- Prove2me | Theorems.hex_7c.hex_81.Thm_ColomboGeneralK2_Odd_s_le_openKnot_of_le
-- name    : ColomboGeneralK2.Odd.s_le_openKnot_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:51.597741+00:00
-- url     : https://prove2.me/theorems/7c81cf66-9612-5958-a10b-e391ad72c709
-- title:
--   Odd: s le open Knot of le
-- statement:
--   Order bridge: open-vector entries from the `s j` position onward lie at
--   or above `s j`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L780-L785
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L780-L785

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

theorem ColomboGeneralK2.Odd.s_le_openKnot_of_le {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {q : Fin (4 * m - 2)} (hq : m - 1 + (D.alpha j : Nat) ≤ (q : Nat)) :
    D.s j ≤ D.openKnot q := by sorry
