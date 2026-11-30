-- Prove2me | Theorems.hex_4f.hex_0a.Thm_ColomboGeneralK2_Odd_List_filter_replicate
-- name    : ColomboGeneralK2.Odd.List_filter_replicate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:53.533133+00:00
-- url     : https://prove2.me/theorems/4f0a3d6a-10bc-5bf0-8ed2-d9700018b899
-- title:
--   Odd: List filter replicate
-- statement:
--   Filtering a constant list is all or nothing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1130-L1137
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1130-L1137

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

theorem ColomboGeneralK2.Odd.List_filter_replicate {α : Type u} (p : α → Bool) (n : Nat) (a : α) :
    (List.replicate n a).filter p = if p a then List.replicate n a else [] := by sorry
