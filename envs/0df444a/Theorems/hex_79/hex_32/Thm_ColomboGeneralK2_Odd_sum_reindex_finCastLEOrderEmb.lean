-- Prove2me | Theorems.hex_79.hex_32.Thm_ColomboGeneralK2_Odd_sum_reindex_finCastLEOrderEmb
-- name    : ColomboGeneralK2.Odd.sum_reindex_finCastLEOrderEmb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:38:11.653231+00:00
-- url     : https://prove2.me/theorems/7932c8f0-359f-581b-890a-ed848ebf2f1c
-- title:
--   Odd: sum reindex fin Cast LEOrder Emb
-- statement:
--   Reindexing a sum along `Fin.castLE` when the lengths are equal.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L257-L264
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L257-L264

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.sum_reindex_finCastLEOrderEmb {a b : Nat} (h : a ≤ b) (heq : a = b)
    (F : Fin b → ℝ) :
    (∑ j : Fin a, F (finCastLEOrderEmb h j)) = ∑ j : Fin b, F j := by sorry
