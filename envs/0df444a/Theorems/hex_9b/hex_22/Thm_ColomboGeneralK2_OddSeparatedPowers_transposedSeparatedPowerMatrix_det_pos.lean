-- Prove2me | Theorems.hex_9b.hex_22.Thm_ColomboGeneralK2_OddSeparatedPowers_transposedSeparatedPowerMatrix_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.transposedSeparatedPowerMatrix_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:25.703768+00:00
-- url     : https://prove2.me/theorems/9b2261a6-73f4-5117-bb06-2c57035470d0
-- title:
--   Odd Separated Powers: transposed Separated Power Matrix det pos
-- statement:
--   The transposed/right-factor separated-powers determinant has the same
--   strict positivity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L573-L582
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L573-L582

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

theorem ColomboGeneralK2.OddSeparatedPowers.transposedSeparatedPowerMatrix_det_pos {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) :
    0 < (Matrix.of fun i j ↦ (z i - y j) ^ r : Matrix (Fin m) (Fin m) ℝ).det := by sorry
