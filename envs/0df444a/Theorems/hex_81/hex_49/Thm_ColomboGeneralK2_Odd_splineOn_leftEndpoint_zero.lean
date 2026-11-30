-- Prove2me | Theorems.hex_81.hex_49.Thm_ColomboGeneralK2_Odd_splineOn_leftEndpoint_zero
-- name    : ColomboGeneralK2.Odd.splineOn_leftEndpoint_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:12.603296+00:00
-- url     : https://prove2.me/theorems/81494085-a294-54f1-810b-4755e3abce5c
-- title:
--   Odd: spline On left Endpoint zero
-- statement:
--   The value at the left endpoint of a window with a simple first knot is
--   zero in every positive degree.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L216-L231
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L216-L231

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

theorem ColomboGeneralK2.Odd.splineOn_leftEndpoint_zero {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    {i k : Nat} (hk : 0 < k) (hsimple : knotAt K i < knotAt K (i + 1)) :
    splineOn K i k (knotAt K i) = 0 := by sorry
