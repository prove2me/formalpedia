-- Prove2me | Theorems.hex_b5.hex_94.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowerMatrix_eq_shifted_mul
-- name    : ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_eq_shifted_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:27.594292+00:00
-- url     : https://prove2.me/theorems/b5943713-cef4-4ecf-91ae-b48753c88a82
-- title:
--   Odd Separated Powers: separated Power Matrix eq shifted mul
-- statement:
--   Shifting the centre does not change the kernel, and gives precisely the
--   binomial matrix factorisation used in the corrected strictness proof.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L56-L68
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L56-L68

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

theorem ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_eq_shifted_mul (m r : Nat) (c : ℝ)
    (y z : Fin m → ℝ) :
    separatedPowerMatrix m r y z = shiftedLeft m r c y * shiftedRight m r c z := by sorry
