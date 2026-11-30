-- Prove2me | Theorems.hex_9e.hex_f5.Thm_ColomboGeneralK2_Odd_card_fin_below
-- name    : ColomboGeneralK2.Odd.card_fin_below
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:06.346441+00:00
-- url     : https://prove2.me/theorems/9ef5a218-9e51-50b0-a660-727940ab835f
-- title:
--   Odd: card fin below
-- statement:
--   The cardinality of the set of `Fin n` elements below a bound.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L42-L64
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L42-L64

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.card_fin_below (n k : Nat) (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ (j : Nat) < k)).card = k := by sorry
