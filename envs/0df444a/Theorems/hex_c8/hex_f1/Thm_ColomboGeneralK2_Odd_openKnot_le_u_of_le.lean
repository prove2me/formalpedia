-- Prove2me | Theorems.hex_c8.hex_f1.Thm_ColomboGeneralK2_Odd_openKnot_le_u_of_le
-- name    : ColomboGeneralK2.Odd.openKnot_le_u_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:02.1874+00:00
-- url     : https://prove2.me/theorems/c8f11a3d-e762-4f0f-a067-71e0f08a1d97
-- title:
--   Odd: open Knot le u of le
-- statement:
--   Order bridge: open-vector entries up to the `u j` position lie at or
--   below `u j`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L789-L794
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L789-L794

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

theorem ColomboGeneralK2.Odd.openKnot_le_u_of_le {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {q : Fin (4 * m - 2)} (hq : (q : Nat) ≤ m - 1 + (D.beta j : Nat)) :
    D.openKnot q ≤ D.u j := by sorry
