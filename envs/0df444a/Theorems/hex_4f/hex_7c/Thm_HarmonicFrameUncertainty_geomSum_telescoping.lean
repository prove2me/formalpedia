-- Prove2me | Theorems.hex_4f.hex_7c.Thm_HarmonicFrameUncertainty_geomSum_telescoping
-- name    : HarmonicFrameUncertainty.geomSum_telescoping
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:36:48.285423+00:00
-- url     : https://prove2.me/theorems/4f7cfa08-e303-5db5-8c81-2d4fcbd050aa
-- title:
--   Geom Sum telescoping (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.geomSum_telescoping` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L666-L683

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.geomSum_telescoping (a b : Nat) (hba : b ≤ a) :
    ∀ n : Nat, b ^ (n + 1) + (a - b) * geomSum a b n = a ^ (n + 1) := by sorry
