-- Prove2me | Theorems.hex_4a.hex_61.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_mul_one
-- name    : Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:14:46.896833+00:00
-- url     : https://prove2.me/theorems/4a61a175-5b15-5350-ae8d-620750d7cd70
-- title:
--   Mul one (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_one` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L175-L177

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.RatQ.mul_one (a : RatQ) : a * 1 ≈ a := by sorry
