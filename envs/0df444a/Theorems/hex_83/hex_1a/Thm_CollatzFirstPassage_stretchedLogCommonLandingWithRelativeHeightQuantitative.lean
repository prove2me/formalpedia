-- Prove2me | Theorems.hex_83.hex_1a.Thm_CollatzFirstPassage_stretchedLogCommonLandingWithRelativeHeightQuantitative
-- name    : CollatzFirstPassage.stretchedLogCommonLandingWithRelativeHeightQuantitative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:46:27.11474+00:00
-- url     : https://prove2.me/theorems/831af71c-6bc8-49cb-a22c-3341f26bc588
-- title:
--   Collatz First Passage: stretched Log Common Landing With Relative Height Quantitative
-- statement:
--   The Collatz First Passage construction uses the stretched Log Common Landing With Relative Height Quantitative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/Solution.lean#L282-L319
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/Solution.lean#L282-L319

import Definitions.hex_c3.hex_c0.Def_FirstPassageLinearTransport_CriticalEndpointConsequences
import Definitions.hex_d3.hex_59.Def_FirstPassageLinearTransport_FixedJointExceptionalOrder
import Definitions.hex_c9.hex_99.Def_FirstPassageLinearTransport_StretchedRelativeHeight
import Definitions.hex_84.hex_95.Def_FirstPassageLinearTransport_Solution
import Theorems.hex_fb.hex_8f.Thm_FirstPassageLinearTransport_stretchedLogCommonLandingWithRelativeHeightQuantitative

set_option autoImplicit true
open CollatzFirstPassage
open Filter
open scoped BigOperators Real Topology

theorem CollatzFirstPassage.stretchedLogCommonLandingWithRelativeHeightQuantitative
    {delta sigma zeta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1)
    (hsigma0 : 0 < sigma) (hsigma : sigma < 1 - delta)
    (hzeta : 0 < zeta) :
    ∃ S : Set ℕ, ∃ c : ℝ,
      0 < c ∧
      (∀ᶠ X : ℕ in atTop,
        (badCount S X : ℝ) ≤
          13 * X * Real.exp (-c * (Real.log X) ^ sigma)) ∧
      (∀ᶠ n : ℕ in atTop,
        n ∈ S →
          ∃ k ell : ℕ,
            (k : ℝ) < (6953 / 1000 : ℝ) * Real.log n ∧
            (ell : ℝ) < (261 / 25 : ℝ) * Real.log n ∧
            orbit k n = rawOrbit ell n ∧
            (orbit k n : ℝ) ≤
              Real.exp ((Real.log n) ^ (1 - delta)) ∧
            (∀ j : ℕ, j ≤ k →
              (orbit j n : ℝ) ≤
                (n : ℝ) * Real.exp
                  (zeta * (Real.log n) ^ (1 - delta))) ∧
            (∀ i : ℕ, i ≤ ell →
              (rawOrbit i n : ℝ) ≤
                (n : ℝ) * Real.exp
                  (zeta * (Real.log n) ^ (1 - delta)))) := by sorry
