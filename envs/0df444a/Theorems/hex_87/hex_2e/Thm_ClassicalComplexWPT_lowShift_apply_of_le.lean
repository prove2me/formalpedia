-- Prove2me | Theorems.hex_87.hex_2e.Thm_ClassicalComplexWPT_lowShift_apply_of_le
-- name    : ClassicalComplexWPT.lowShift_apply_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:01:51.239512+00:00
-- url     : https://prove2.me/theorems/872ef398-9a2c-5f8c-8d27-b1c9164303b6
-- title:
--   Classical Complex WPT: low Shift apply of le
-- statement:
--   The Classical Complex WPT construction uses the low Shift apply of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/L1Division.lean#L97-L102
-- source:
--   https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/L1Division.lean#L97-L102

import Definitions.hex_83.hex_80.Def_ClassicalComplexWPT_WeightedSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Constructions
import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
set_option autoImplicit true
open Finset
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
variable {A : Type*}

theorem ClassicalComplexWPT.lowShift_apply_of_le (d : ℕ) (f : L1Coeff (A × ℕ)) (a : A) {n : ℕ}
    (hn : d ≤ n) : lowShift d f (a,n) = f (a, n - d) := by sorry
