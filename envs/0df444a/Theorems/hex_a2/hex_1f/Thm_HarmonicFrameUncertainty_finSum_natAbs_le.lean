-- Prove2me | Theorems.hex_a2.hex_1f.Thm_HarmonicFrameUncertainty_finSum_natAbs_le
-- name    : HarmonicFrameUncertainty.finSum_natAbs_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:09.476616+00:00
-- url     : https://prove2.me/theorems/a21fe9ed-cd6e-5571-b92c-03b22c0bceca
-- title:
--   Fin Sum nat Abs le (ARR-2026-5J8Y4A595W95V8TT)
-- statement:
--   Formalized theorem `HarmonicFrameUncertainty.finSum_natAbs_le` from **Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Envelopes, Babel-Welch Frame Defects, and Sharp Fejer-Gibbs Bounds** (`ARR-2026-5J8Y4A595W95V8TT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1133-L1141

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.finSum_natAbs_le :
    ∀ (n : Nat) (f : Fin n -> Int),
      (finSum n f).natAbs ≤ finSumNat n (fun i => (f i).natAbs) := by sorry
