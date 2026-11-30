-- Prove2me | Theorems.hex_4b.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_congr
-- name    : ColomboGeneralK2.Odd.knotAt_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:28.388237+00:00
-- url     : https://prove2.me/theorems/4baa29c8-5f45-5404-803a-a7f660e60628
-- title:
--   Odd: knot At congr
-- statement:
--   Clamped access is invariant under pointwise equality of vectors.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L334-L338
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L334-L338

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

theorem ColomboGeneralK2.Odd.knotAt_congr {n : Nat} [NeZero n] {K K' : Fin n → ℝ} (h : ∀ i : Fin n, K i = K' i) :
    knotAt K = knotAt K' := by sorry
