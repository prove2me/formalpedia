-- Prove2me | Theorems.hex_70.hex_91.Thm_Hadamard_ZeroCounting_card_zeros_le_of_max_one_maxModulus
-- name    : Hadamard.ZeroCounting.card_zeros_le_of_max_one_maxModulus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:47.797064+00:00
-- url     : https://prove2.me/theorems/70912d60-5880-4cee-8fe6-0c45ac3bc70d
-- title:
--   Zero Counting: card zeros le of max one max Modulus
-- statement:
--   The Zero Counting construction uses the card zeros le of max one max Modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L438-L630
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/ZeroCounting.lean#L438-L630

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn

theorem Hadamard.ZeroCounting.card_zeros_le_of_max_one_maxModulus (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf_entire : Differentiable ℂ f) (hf0 : f 0 ≠ 0) :
    (({u : ℂ |
          u ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|)).support ∧ ‖u‖ ≤ R / 2} :
        Set ℂ).ncard : ℝ)
      ≤ (Real.log (max 1 (maxModulus f R)) - Real.log ‖f 0‖) / Real.log 2 := by sorry
