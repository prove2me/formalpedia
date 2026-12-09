-- Prove2me | Theorems.hex_82.hex_78.Thm_Noba2021_Bridges_barrierGapAcrossLeg
-- name    : Noba2021.Bridges.barrierGapAcrossLeg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:50:26.004396+00:00
-- url     : https://prove2.me/theorems/8278616d-30dc-5bb4-a7dd-3cd957bacb36
-- title:
--   Reserve gap transfers across successive one-sided reflected legs
-- statement:
--   The upper leg increases the gap toward the width perturbation, and the lower leg decreases it toward zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_17.hex_97.Thm_Noba2021_Bridges_clippedGapSaturation
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem Noba2021.Bridges.barrierGapAcrossLeg (ε g m : ℝ) (hg : g ∈ Icc 0 ε) :
    let l := max 0 m - max 0 (m-(ε-g))
    let r := max 0 m - max 0 (m-g)
    g+l ∈ Icc g ε ∧ g-r ∈ Icc 0 g ∧
    (ε ≤ m → g+l = ε ∧ g-r = 0) := by sorry
