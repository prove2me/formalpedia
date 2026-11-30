-- Prove2me | Theorems.hex_90.hex_ab.Thm_ColomboGeneralK2_Odd_fineSample_block
-- name    : ColomboGeneralK2.Odd.fineSample_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:16:43.818666+00:00
-- url     : https://prove2.me/theorems/90abe5af-c502-58e3-8fe5-e99c5f35622f
-- title:
--   Odd: fine Sample block
-- statement:
--   Each sample sits in a flat block of its copies with strict neighbours.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1364-L1409
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1364-L1409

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

theorem ColomboGeneralK2.Odd.fineSample_block {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) (r : Fin (2 * m)) :
    (∀ j, fineSampleAnchor D x r ≤ j → j < fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) →
      knotAt (fineKnotVector D x) j = x r) ∧
    (0 < fineSampleAnchor D x r → knotAt (fineKnotVector D x) (fineSampleAnchor D x r - 1) < x r) ∧
    (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) < 4 * m - 2 + 2 * m * (m - 1) →
      x r < knotAt (fineKnotVector D x) (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1))) := by sorry
