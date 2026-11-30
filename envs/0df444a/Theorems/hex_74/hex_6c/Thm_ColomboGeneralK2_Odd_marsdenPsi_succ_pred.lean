-- Prove2me | Theorems.hex_74.hex_6c.Thm_ColomboGeneralK2_Odd_marsdenPsi_succ_pred
-- name    : ColomboGeneralK2.Odd.marsdenPsi_succ_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:26.648512+00:00
-- url     : https://prove2.me/theorems/746c1061-73b6-58d0-b777-8b095d5d1c2d
-- title:
--   Odd: marsden Psi succ pred
-- statement:
--   The shifted window's Marsden factor shares its middle with the unshifted
--   window: `ψ(i-1, d+1) = (t - K i) * ψ(i, d)`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L314-L331
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L314-L331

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

theorem ColomboGeneralK2.Odd.marsdenPsi_succ_pred {n : Nat} [NeZero n] (K : Fin n → ℝ) {d i : Nat}
    (hi : 0 < i) (t : ℝ) :
    marsdenPsi K (d + 1) (i - 1) t = (t - knotAt K i) * marsdenPsi K d i t := by sorry
