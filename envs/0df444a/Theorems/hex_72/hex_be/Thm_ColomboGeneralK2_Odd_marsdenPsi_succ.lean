-- Prove2me | Theorems.hex_72.hex_be.Thm_ColomboGeneralK2_Odd_marsdenPsi_succ
-- name    : ColomboGeneralK2.Odd.marsdenPsi_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:00.955765+00:00
-- url     : https://prove2.me/theorems/72bee5d8-92c2-5c3a-8e0f-5d8ed8eda902
-- title:
--   Odd: marsden Psi succ
-- statement:
--   Splitting the top Marsden factor off the product.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L306-L310
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L306-L310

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

theorem ColomboGeneralK2.Odd.marsdenPsi_succ {n : Nat} [NeZero n] (K : Fin n → ℝ) (d i : Nat) (t : ℝ) :
    marsdenPsi K (d + 1) i t = marsdenPsi K d i t * (t - knotAt K (i + d + 1)) := by sorry
