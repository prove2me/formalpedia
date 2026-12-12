-- Prove2me | Theorems.hex_7b.hex_2d.Thm_HarmonicFrameUncertainty_int_lt_or_ge
-- name    : HarmonicFrameUncertainty.int_lt_or_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:36:28.631254+00:00
-- url     : https://prove2.me/theorems/7b2d3cef-baef-5be7-9dff-a4bf0578aa82
-- title:
--   Int lt or ge (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.int_lt_or_ge` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L73-L74

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by sorry
