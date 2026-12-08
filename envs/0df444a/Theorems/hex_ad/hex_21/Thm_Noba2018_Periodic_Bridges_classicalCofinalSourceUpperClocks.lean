-- Prove2me | Theorems.hex_ad.hex_21.Thm_Noba2018_Periodic_Bridges_classicalCofinalSourceUpperClocks
-- name    : Noba2018.Periodic.Bridges.classicalCofinalSourceUpperClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:00:18.237369+00:00
-- url     : https://prove2.me/theorems/ad21d9aa-7503-5eb4-900d-a8b2ec74154c
-- title:
--   ClassicalCofinalSourceUpperClocks
-- statement:
--   Localize the actual classical dividend measure at a cofinal source cutoff and preserve the original payment convention at ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem beforeStrictUpperPassage_le
    (X : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (b : ℝ)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) < twoSidedExitUpTime X b ω) :
    X.X t ω ≤ b := by
  by_contra! h
  have h' : twoSidedExitUpTime X b ω ≤ (t : ℝ≥0∞) :=
    (iInf_le _ t).trans (iInf_le _ h)
  exact (not_lt_of_ge h') ht

/-- An adapted, monotone cofinal family of strict upper clocks for the original
source. No-positive-jumps makes the same deterministic bound valid at the
clock itself, with no first-moment hypothesis. -/

theorem Noba2018.Periodic.Bridges.classicalCofinalSourceUpperClocks (X : SpectrallyNegativeLevy P 𝓕) :
    let S := fun k : ℕ => twoSidedExitUpTime X ((k : ℝ) + 1)
    (∀ k, IsStoppingTime 𝓕.rightCont (S k)) ∧
    (∀ ω, Monotone (fun k => S k ω)) ∧
    (∀ ω, (⨆ k : ℕ, S k ω) = ⊤) ∧
    ∀ ω k (t : ℝ≥0), (t : ℝ≥0∞) ≤ S k ω → X.X t ω ≤ (k : ℝ) + 1 := by sorry
