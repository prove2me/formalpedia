-- Prove2me | Theorems.hex_51.hex_08.Thm_ColomboGeneralK2_Odd_strictMono_fin_of_succ
-- name    : ColomboGeneralK2.Odd.strictMono_fin_of_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:34.059023+00:00
-- url     : https://prove2.me/theorems/5108aa92-150b-5eee-9458-d4cc220bbfba
-- title:
--   Odd: strict Mono fin of succ
-- statement:
--   Consecutive strict monotonicity on `Fin k` yields strict monotonicity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L914-L938
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L914-L938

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

theorem ColomboGeneralK2.Odd.strictMono_fin_of_succ {k : Nat} {f : Fin k → Fin k}
    (h : ∀ a b : Fin k, (b : Nat) = (a : Nat) + 1 → f a < f b) : StrictMono f := by sorry
