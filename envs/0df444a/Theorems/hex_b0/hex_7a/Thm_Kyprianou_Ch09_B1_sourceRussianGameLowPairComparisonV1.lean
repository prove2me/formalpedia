-- Prove2me | Theorems.hex_b0.hex_7a.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowPairComparisonV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameLowPairComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:25:10.146472+00:00
-- url     : https://prove2.me/theorems/b07ab4aa-f16b-5e82-88ce-1c6f675af279
-- title:
--   Low-penalty pair payoff comparison
-- statement:
--   Apply the payoff comparison at the earlier of the two stopped paths with the correct tie convention.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Comparing the unclipped candidate with the actual Russian-game payoff
uses only the obstacle bounds and the exact contacts of the two strategies.
Both infinite stops produce the same zero terminal payoff. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameLowPairComparisonV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (v : ℝ → ℝ)
    (w : Ω) (τ σ : Ω → WithTop ℝ≥0) :
    let ρ := min (τ w) (σ w)
    let A := fun t : ℝ≥0 => Real.exp (-q * (t : ℝ) + X t w)
    let Y := fun t : ℝ≥0 => max x (pathSupAt X (↑t : WithTop ℝ≥0) w) - X t w
    let G := match ρ with
      | ⊤ => 0
      | (t : ℝ≥0) => A t * v (Y t)
    (∀ t, 0 ≤ Y t) →
    (∀ y ≥ 0, Real.exp y ≤ v y ∧ v y ≤ Real.exp y + δ) →
    (∀ y ≥ z, v y = Real.exp y) → v 0 = 1 + δ →
    ((∀ t : ℝ≥0, τ w = ↑t → z ≤ Y t) → G ≤ russianGameGain X q x δ τ σ w) ∧
    ((∀ t : ℝ≥0, σ w = ↑t → Y t = 0) → russianGameGain X q x δ τ σ w ≤ G) := by sorry
