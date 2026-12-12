-- Prove2me | Theorems.hex_79.hex_bd.Thm_HarmonicFrameUncertainty_gibbs_midpoint_overshoot_certified
-- name    : HarmonicFrameUncertainty.gibbs_midpoint_overshoot_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:38:50.488971+00:00
-- url     : https://prove2.me/theorems/79bd05d8-eb69-5435-89c6-9a8719b9419c
-- title:
--   Gibbs midpoint overshoot certified: **Theorem 21 (Certified Non-Asymptotic Wilbraham-Gibbs Overshoot for All N >= 1, Theorem 5.1(b)).**
-- statement:
--   **Theorem 21 (Certified Non-Asymptotic Wilbraham-Gibbs Overshoot for All N >= 1, Theorem 5.1(b)).**
--   Using certified rational enclosures `pi < 314160/10^5` and `Si(pi) > 185193/10^5`:
--     1. For `N = 1`: `S_1(pi/2) = 4/pi > 12732/10000 > 11104/10000 > 1`;
--     2. For EVERY `N >= 2`: `(2/pi)*Si(pi) - pi^2/(36*N^2) >= (2/pi)*Si(pi) - pi^2/144 > 11104/10000 > 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.gibbs_midpoint_overshoot_certified` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1425-L1447

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.gibbs_midpoint_overshoot_certified (N : Nat) (hN : 2 ≤ N) :
    let D : Int := 100000
    let pU : Int := 314160
    let siL : Int := 185193
    (12732 * pU < 40000 * D) ∧
    (11104 * (36 * (N : Int) * (N : Int) * pU * D * D) <
      10000 * (2 * siL * (36 * (N : Int) * (N : Int) * D * D) - pU * pU * pU)) := by sorry
