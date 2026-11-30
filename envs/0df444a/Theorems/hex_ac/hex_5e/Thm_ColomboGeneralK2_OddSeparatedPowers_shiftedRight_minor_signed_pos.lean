-- Prove2me | Theorems.hex_ac.hex_5e.Thm_ColomboGeneralK2_OddSeparatedPowers_shiftedRight_minor_signed_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.shiftedRight_minor_signed_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:53.597766+00:00
-- url     : https://prove2.me/theorems/ac5e0247-50ba-5b39-bf8e-cb41d578b57b
-- title:
--   Odd Separated Powers: shifted Right minor signed pos
-- statement:
--   Every maximal minor of the right shifted factor has the same positive
--   signed determinant after reversing its exponent rows.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L491-L519
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L491-L519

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

theorem ColomboGeneralK2.OddSeparatedPowers.shiftedRight_minor_signed_pos {m r : Nat} {c : ℝ} {z : Fin m → ℝ}
    (hz : StrictMono z) (hzpos : ∀ j, 0 < z j - c) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((Fin.revPerm (n := m)).sign : ℝ) *
      ((shiftedRight m r c z).submatrix e id).det := by sorry
