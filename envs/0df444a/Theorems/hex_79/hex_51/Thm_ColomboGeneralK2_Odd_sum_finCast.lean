-- Prove2me | Theorems.hex_79.hex_51.Thm_ColomboGeneralK2_Odd_sum_finCast
-- name    : ColomboGeneralK2.Odd.sum_finCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:18.42065+00:00
-- url     : https://prove2.me/theorems/79519559-5388-4131-9d1f-956931411ac5
-- title:
--   Odd: sum fin Cast
-- statement:
--   Reindexing a finite sum to a provably equal index type, keeping values.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L402-L407
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L402-L407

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

theorem ColomboGeneralK2.Odd.sum_finCast {n m : Nat} (h : n = m) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) = ∑ i : Fin m, f ⟨(i : Nat), by
      have : (i : Nat) < n := by omega
      exact this⟩ := by sorry
