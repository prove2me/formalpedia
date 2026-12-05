-- Prove2me | Theorems.hex_93.hex_61.Thm_Kyprianou_Ch08_StageB_killedOccupationAtFirstReset
-- name    : Kyprianou.Ch08.StageB.killedOccupationAtFirstReset
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:30.112703+00:00
-- url     : https://prove2.me/theorems/9361f644-0114-5fed-99f5-a864aba24ce6
-- title:
--   Killed occupation splits at the first successful reset
-- statement:
--   The killed path reward is its initial interval reward plus the exponentially discounted restarted reward on upper success.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0a.hex_3f.Thm_Kyprianou_Ch08_StageB_translateDiscountedPositiveTimeIntegralV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- Split a killed path occupation at its first successful upward reset.
No horizon or integrability assumption is needed for the nonnegative reward. -/

theorem Kyprianou.Ch08.StageB.killedOccupationAtFirstReset (q c : ℝ) (V B Z : ℝ≥0 → ℝ)
    (hB : Measurable B) (hZ : Measurable Z) (H U L H' : ℝ≥0∞)
    (hMin : min H U = min L U) (hTie : L = U → U = ⊤)
    (hBefore : ∀ t : ℝ≥0, (t : ℝ≥0∞) < U → V t = B t)
    (hAfter : ∀ r : ℝ≥0, U = (r : ℝ≥0∞) → U < L →
      (∀ s, V (r+s) = Z s) ∧ H = U + H') :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    K H V = K (min L U) B +
      (if U < L then ENNReal.ofReal (Real.exp (-q * (U.toNNReal : ℝ))) else 0) * K H' Z := by sorry
