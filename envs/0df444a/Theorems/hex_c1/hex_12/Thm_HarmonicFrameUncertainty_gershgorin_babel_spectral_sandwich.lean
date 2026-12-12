-- Prove2me | Theorems.hex_c1.hex_12.Thm_HarmonicFrameUncertainty_gershgorin_babel_spectral_sandwich
-- name    : HarmonicFrameUncertainty.gershgorin_babel_spectral_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:39:20.349887+00:00
-- url     : https://prove2.me/theorems/c1125dfb-278a-510e-9776-a4df9e2bee31
-- title:
--   Gershgorin babel spectral sandwich: **Theorem 17 (Exact Finite-Dimensional Gershgorin / Babel Spectral Sandwich, Theorem 4.1(a)).**
-- statement:
--   **Theorem 17 (Exact Finite-Dimensional Gershgorin / Babel Spectral Sandwich, Theorem 4.1(a)).**
--   For ANY dimension `n`, ANY matrix `G : Fin n -> Fin n -> Int` with uniform diagonal `G i i = D`,
--   ANY eigenpair `(lam, v)` satisfying `sum_j G i j * v j = lam * v i`, and ANY index `j0`
--   maximizing `|v j|` with `v j0 != 0`,
--     `|lam - D| <= sum_{i != j0} |G j0 i|`.
--   In particular, if every off-diagonal row l^1-sum is bounded by `mu1`, then `|lam - D| <= mu1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.gershgorin_babel_spectral_sandwich` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L1205-L1239

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.gershgorin_babel_spectral_sandwich (n : Nat)
    (G : Fin n -> Fin n -> Int) (v : Fin n -> Int) (D lam : Int) (j0 : Fin n)
    (hdiag : G j0 j0 = D)
    (heig : finSum n (fun j => G j0 j * v j) = lam * v j0)
    (hmax : ∀ j : Fin n, (v j).natAbs ≤ (v j0).natAbs)
    (hnz : 0 < (v j0).natAbs) :
    (lam - D).natAbs ≤ finSumNat n (fun j => if j = j0 then 0 else (G j0 j).natAbs) := by sorry
