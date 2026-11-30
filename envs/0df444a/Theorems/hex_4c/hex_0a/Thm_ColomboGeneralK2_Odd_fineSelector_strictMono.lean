-- Prove2me | Theorems.hex_4c.hex_0a.Thm_ColomboGeneralK2_Odd_fineSelector_strictMono
-- name    : ColomboGeneralK2.Odd.fineSelector_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:16:44.555639+00:00
-- url     : https://prove2.me/theorems/4c0a98a3-6f65-5c6d-86fa-0eef52e8efa2
-- title:
--   Odd: fine Selector strict Mono
-- statement:
--   The selector values are strictly increasing across samples.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1457-L1484
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1457-L1484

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

theorem ColomboGeneralK2.Odd.fineSelector_strictMono {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (hx : StrictMono x) : StrictMono (fun r => fineSelectorVal D x r) := by sorry
