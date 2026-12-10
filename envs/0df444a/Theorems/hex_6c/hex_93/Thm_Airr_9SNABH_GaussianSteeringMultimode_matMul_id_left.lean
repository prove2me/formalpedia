-- Prove2me | Theorems.hex_6c.hex_93.Thm_Airr_9SNABH_GaussianSteeringMultimode_matMul_id_left
-- name    : Airr_9SNABH.GaussianSteeringMultimode.matMul_id_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:59.50452+00:00
-- url     : https://prove2.me/theorems/6c93219d-8377-5a1b-b22c-cbd2644749af
-- title:
--   Mat Mul id left (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.matMul_id_left` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L375-L385

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.matMul_id_left {m n : Nat} (A : MatQ m n) : matMul (matId m) A ≈ₘ A := by sorry
