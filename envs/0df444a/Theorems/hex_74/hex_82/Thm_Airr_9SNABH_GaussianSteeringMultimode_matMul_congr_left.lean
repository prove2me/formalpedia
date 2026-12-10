-- Prove2me | Theorems.hex_74.hex_82.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_congr_left
-- name    : Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:46.950212+00:00
-- url     : https://prove2.me/theorems/7482df3c-8656-58ba-bd19-2a66ecdc6971
-- title:
--   Mat Mul congr left (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_left` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L402-L404

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.matMul_congr_left {m k n : Nat} {A B : MatQ m k} (h : A ≈ₘ B) (C : MatQ k n) :
    matMul A C ≈ₘ matMul B C := by sorry
