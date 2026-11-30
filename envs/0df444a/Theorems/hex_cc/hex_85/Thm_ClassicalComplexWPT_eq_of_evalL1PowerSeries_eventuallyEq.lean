-- Prove2me | Theorems.hex_cc.hex_85.Thm_ClassicalComplexWPT_eq_of_evalL1PowerSeries_eventuallyEq
-- name    : ClassicalComplexWPT.eq_of_evalL1PowerSeries_eventuallyEq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:12:03.22678+00:00
-- url     : https://prove2.me/theorems/cc851a08-b3a0-5969-8e0b-d7c8a204ebf7
-- title:
--   Classical Complex WPT: eq of eval L1 Power Series eventually Eq
-- statement:
--   The analytic function on the unit disc represented by an `ℓ¹` sequence
--   determines every coefficient.  The hypothesis is stated as germ equality,
--   which is exactly what is available after shrinking the common analytic
--   neighborhood in preparation uniqueness.
--
--   Source: https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PreparationUniqueness.lean#L222-L255
-- source:
--   https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PreparationUniqueness.lean#L222-L255

import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
import Definitions.hex_c4.hex_6a.Def_ClassicalComplexWPT_L1PowerSeries
import Definitions.hex_8c.hex_30.Def_ClassicalComplexWPT_Basic
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Mathlib.Analysis.Analytic.Uniqueness
import Definitions.hex_fd.hex_4d.Def_ClassicalComplexWPT_PreparationUniqueness
set_option autoImplicit true
open Filter
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT

theorem ClassicalComplexWPT.eq_of_evalL1PowerSeries_eventuallyEq (a b : L1Sequence)
    (h : (fun w ↦ evalL1PowerSeries a w) =ᶠ[nhds 0]
      (fun w ↦ evalL1PowerSeries b w)) : a = b := by sorry
