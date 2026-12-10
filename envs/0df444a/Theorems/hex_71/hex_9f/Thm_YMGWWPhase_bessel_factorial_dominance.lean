-- Prove2me | Theorems.hex_71.hex_9f.Thm_YMGWWPhase_bessel_factorial_dominance
-- name    : YMGWWPhase.bessel_factorial_dominance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:45:05.137425+00:00
-- url     : https://prove2.me/theorems/719f6e84-6038-541e-b4d4-9ae3ea2647f3
-- title:
--   Bessel factorial dominance (ARR-2026-5NV93DX2G88CMRGR)
-- statement:
--   Formalized theorem `YMGWWPhase.bessel_factorial_dominance` from **Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wadia Third-Order Phase Transition in 2D Lattice Yang-Mills Theory** (`ARR-2026-5NV93DX2G88CMRGR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GWWPhaseCerts.lean` (`ARR-2026-5NV93DX2G88CMRGR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean#L42-L50

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem YMGWWPhase.bessel_factorial_dominance (m r : Nat) : fact m * fact r <= fact (m + r) := by sorry
