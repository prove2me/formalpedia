-- Prove2me | Theorems.hex_bb.hex_0c.Thm_ColomboGeneralK2_Odd_aCoeff_of_band
-- name    : ColomboGeneralK2.Odd.aCoeff_of_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:36.395002+00:00
-- url     : https://prove2.me/theorems/bb0cc94b-5ca4-55a7-8e3c-5cf2e3109a06
-- title:
--   Odd: a Coeff of band
-- statement:
--   `aCoeff` in the band region, expanded to its ratio.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L374-L378
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L374-L378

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

theorem ColomboGeneralK2.Odd.aCoeff_of_band {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (i k : Nat)
    (hnot : ¬ i + k + 1 < insertPos K τ) (hlt : i < insertPos K τ) :
    aCoeff K τ i k =
      (τ - knotAt K i) / (knotAt (insertKnot K τ) (i + k + 1) - knotAt K i) := by sorry
