-- Prove2me | Theorems.hex_81.hex_67.Thm_ColomboGeneralK2_OddSeparatedPowers_rightSeparatedPowers_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.rightSeparatedPowers_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:02.236079+00:00
-- url     : https://prove2.me/theorems/8167c025-3240-5449-b3c8-7ee161a17f17
-- title:
--   Odd Separated Powers: right Separated Powers det pos
-- statement:
--   The form used for the right block: the upper points index rows and the
--   lower points index columns.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L586-L590
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L586-L590

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section

theorem ColomboGeneralK2.OddSeparatedPowers.rightSeparatedPowers_det_pos {m r : Nat} {z w : Fin m → ℝ}
    (hz : StrictMono z) (hw : StrictMono w) (hzw : ∀ i j, z i < w j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (w i - z j) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by sorry
