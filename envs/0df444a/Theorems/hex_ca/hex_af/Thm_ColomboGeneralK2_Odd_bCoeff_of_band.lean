-- Prove2me | Theorems.hex_ca.hex_af.Thm_ColomboGeneralK2_Odd_bCoeff_of_band
-- name    : ColomboGeneralK2.Odd.bCoeff_of_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:33.263758+00:00
-- url     : https://prove2.me/theorems/caaf1775-e7e8-56d6-b69b-1980debad7b3
-- title:
--   Odd: b Coeff of band
-- statement:
--   `bCoeff` in the band region, expanded to its ratio.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L381-L386
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L381-L386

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

theorem ColomboGeneralK2.Odd.bCoeff_of_band {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (i k : Nat)
    (hnot : ¬ i + k + 1 < insertPos K τ) (hlt : i < insertPos K τ) :
    bCoeff K τ i k =
      (knotAt (insertKnot K τ) (i + k + 2) - τ) /
        (knotAt (insertKnot K τ) (i + k + 2) - knotAt (insertKnot K τ) (i + 1)) := by sorry
