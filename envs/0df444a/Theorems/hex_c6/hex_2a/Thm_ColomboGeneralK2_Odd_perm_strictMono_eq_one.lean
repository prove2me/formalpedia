-- Prove2me | Theorems.hex_c6.hex_2a.Thm_ColomboGeneralK2_Odd_perm_strictMono_eq_one
-- name    : ColomboGeneralK2.Odd.perm_strictMono_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:09.404874+00:00
-- url     : https://prove2.me/theorems/c62ac84a-8af1-4f4a-99eb-09e9ec03b6a3
-- title:
--   Odd: perm strict Mono eq one
-- statement:
--   A strictly increasing permutation of `Fin k` is the identity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L941-L956
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L941-L956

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

theorem ColomboGeneralK2.Odd.perm_strictMono_eq_one {k : Nat} (σ : Equiv.Perm (Fin k)) :
    StrictMono (σ : Fin k → Fin k) → σ = 1 := by sorry
