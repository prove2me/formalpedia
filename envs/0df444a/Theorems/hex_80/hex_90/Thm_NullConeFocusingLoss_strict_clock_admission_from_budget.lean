-- Prove2me | Theorems.hex_80.hex_90.Thm_NullConeFocusingLoss_strict_clock_admission_from_budget
-- name    : NullConeFocusingLoss.strict_clock_admission_from_budget
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T15:19:03.162588+00:00
-- url     : https://prove2.me/theorems/8090b44c-8c9b-55a2-899e-635b0409c534
-- title:
--   Strict clock admission from a bounded focusing-loss budget
-- statement:
--   For a finite weighted set of zero-focusing readings, suppose each reading differs from a flat reading bound by at most that bound times its density defect. Apply the cubic starting-score bound to their nonnegative weights. Supply upper bounds on the bare and amplified focusing losses as finite shell sums with tails. If the starting-score lower bound exceeds the amplified loss cap plus half the bare loss cap by a positive margin m, the corrected score is at least m. Given the squared-score and transfer inequalities for the admitted projection and a positive norm bound C, its norm is at least m/C and its squared norm at least m²/C².
-- source:
--   https://arxiv.org/html/2611.34924v1#A3.E13

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem NullConeFocusingLoss.strict_clock_admission_from_budget {ι κ : Type*} [Fintype ι] [Fintype κ]
    (flatFloor flatLimit : ℝ)
    (weight reading defect : ι → ℝ)
    (bareShell amplifiedShell : κ → ℝ)
    (bareTail amplifiedTail bareLoss amplifiedLoss : ℝ)
    (rawNorm movingError normBound admittedNorm margin : ℝ)
    (hfloor : (1 / 2 : ℝ) ≤ flatFloor) (horder : flatFloor ≤ flatLimit)
    (hlimit : flatLimit ≤ 1) (hweight : ∀ i, 0 ≤ weight i)
    (hreading : ∀ i, 0 ≤ reading i) (hreadingLimit : ∀ i, reading i ≤ flatLimit)
    (hdensity : ∀ i, flatLimit - reading i ≤ flatLimit * defect i)
    (hbare : bareLoss ≤ (∑ j, bareShell j) + bareTail)
    (hamplified : amplifiedLoss ≤ (∑ j, amplifiedShell j) + amplifiedTail)
    (hraw : 0 ≤ rawNorm) (herror : 0 ≤ movingError)
    (hbound : 0 < normBound) (hrawBound : rawNorm ≤ normBound)
    (htransfer : rawNorm - movingError ≤ admittedNorm) (hpositive : 0 < margin) :
    let densityLower := ∑ i, weight i *
      (flatFloor ^ 2 * (flatFloor - 1 / 2) -
        (3 * flatLimit ^ 2 - flatLimit) * flatLimit * defect i)
    let start := ∑ i, weight i * (reading i ^ 2 * (reading i - 1 / 2))
    let corrected := start - amplifiedLoss - bareLoss / 2
    margin ≤ densityLower - ((∑ j, amplifiedShell j) + amplifiedTail) -
      ((∑ j, bareShell j) + bareTail) / 2 →
    2 * corrected ≤ rawNorm ^ 2 - movingError ^ 2 →
    margin ≤ corrected ∧ margin / normBound ≤ admittedNorm ∧
      margin ^ 2 / normBound ^ 2 ≤ admittedNorm ^ 2 := by
  sorry
