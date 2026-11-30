-- Prove2me | Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
-- name    : ColomboGeneralK2.Odd.knotAt_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:11.173702+00:00
-- url     : https://prove2.me/theorems/b91a088b-0d7b-4fcf-92a8-9453f4e3a1ec
-- title:
--   Odd: knot At mono
-- statement:
--   Clamping preserves monotonicity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L44-L56
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L44-L56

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

theorem ColomboGeneralK2.Odd.knotAt_mono {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) :
    Monotone (knotAt K) := by sorry
