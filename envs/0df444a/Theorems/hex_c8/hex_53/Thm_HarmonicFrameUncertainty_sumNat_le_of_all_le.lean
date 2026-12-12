-- Prove2me | Theorems.hex_c8.hex_53.Thm_HarmonicFrameUncertainty_sumNat_le_of_all_le
-- name    : HarmonicFrameUncertainty.sumNat_le_of_all_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:37:57.71966+00:00
-- url     : https://prove2.me/theorems/c853b388-7c10-5529-ab36-202900d0ea0f
-- title:
--   Sum Nat le of all le (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.sumNat_le_of_all_le` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1023-L1030

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.sumNat_le_of_all_le (m : Nat) :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ m) → sumNat xs ≤ xs.length * m := by sorry
