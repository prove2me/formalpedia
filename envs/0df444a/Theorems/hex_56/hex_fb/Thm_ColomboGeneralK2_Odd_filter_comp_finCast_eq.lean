-- Prove2me | Theorems.hex_56.hex_fb.Thm_ColomboGeneralK2_Odd_filter_comp_finCast_eq
-- name    : ColomboGeneralK2.Odd.filter_comp_finCast_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:43.981233+00:00
-- url     : https://prove2.me/theorems/56fbcee5-c442-51ce-9a4a-507d7c3d33f5
-- title:
--   Odd: filter comp fin Cast eq
-- statement:
--   The filter of an equality predicate is stable under the Fin index shuffle.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L594-L618
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L594-L618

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

theorem ColomboGeneralK2.Odd.filter_comp_finCast_eq {n m : Nat} [NeZero n] [NeZero m] (K : Fin m → ℝ) (τ : ℝ)
    (h : n = m) :
    (Finset.univ.filter (fun i : Fin n => K ⟨(i : Nat), by omega⟩ = τ)) =
      (Finset.univ.filter (fun i : Fin m => K i = τ)).map (finCastShuffleEmb h.symm).toEmbedding := by sorry
