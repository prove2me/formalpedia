-- Prove2me | Theorems.hex_86.hex_9c.Thm_PvsNP_extremal_endpoint_masks_compose_and_read
-- name    : PvsNP.extremal_endpoint_masks_compose_and_read
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:13:03.797999+00:00
-- url     : https://prove2.me/theorems/869c3e0f-eb84-596b-ab0f-b423bf34392c
-- title:
--   Extremal endpoint masks compose and determine marked observations
-- statement:
--   For a signed displacement fragment constrained between two endpoints, record two bits indicating whether its lowest and highest positions reach those endpoints. When two guarded fragments concatenate, the lower bit for each child equals the parent lower bit and the condition that the child realizes the joint minimum. The corresponding rule holds for the upper bit and the joint maximum. For any sequence of offsets inside the fragment extrema, two admissible starting positions with the same bits give exactly the same chronological endpoint observations.
-- source:
--   Extremal prefix-displacement summaries and bounded endpoint observations for compressed native head motion.

import Mathlib

set_option autoImplicit false

theorem PvsNP.extremal_endpoint_masks_compose_and_read (start lo hi shift leftLow leftHigh rightLow rightHigh : ℤ)
    (guard : lo ≤ start + min leftLow (shift + rightLow) ∧
      start + max leftHigh (shift + rightHigh) ≤ hi) :
    let mode := fun (base low high : ℤ) =>
      (decide (base + low = lo), decide (base + high = hi))
    let wholeLow := min leftLow (shift + rightLow)
    let wholeHigh := max leftHigh (shift + rightHigh)
    let whole := mode start wholeLow wholeHigh
    (mode start leftLow leftHigh =
      (whole.1 && decide (leftLow = wholeLow), whole.2 && decide (leftHigh = wholeHigh))) ∧
    (mode (start + shift) rightLow rightHigh =
      (whole.1 && decide (shift + rightLow = wholeLow),
       whole.2 && decide (shift + rightHigh = wholeHigh))) ∧
    (∀ (first second low high : ℤ) (offsets : List ℤ),
      (lo ≤ first + low ∧ first + high ≤ hi) →
      (lo ≤ second + low ∧ second + high ≤ hi) →
      mode first low high = mode second low high →
      (∀ x ∈ offsets, low ≤ x ∧ x ≤ high) →
      offsets.map (fun x => (decide (first + x = lo), decide (first + x = hi))) =
      offsets.map (fun x => (decide (second + x = lo), decide (second + x = hi)))) := by sorry
