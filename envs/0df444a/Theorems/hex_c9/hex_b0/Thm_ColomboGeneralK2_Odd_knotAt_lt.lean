-- Prove2me | Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
-- name    : ColomboGeneralK2.Odd.knotAt_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:55.200596+00:00
-- url     : https://prove2.me/theorems/c9b0cad5-7be6-4172-9792-ffdc9e156c2d
-- title:
--   Odd: knot At lt
-- statement:
--   The Odd construction uses the knot At lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L34-L36
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L34-L36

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

theorem ColomboGeneralK2.Odd.knotAt_lt {n : Nat} [NeZero n] (K : Fin n → ℝ) (j : Nat) (h : j < n) :
    knotAt K j = K ⟨j, h⟩ := by sorry
