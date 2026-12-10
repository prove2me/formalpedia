-- Prove2me | Theorems.hex_cf.hex_9b.Thm_Airr_9SNABH_GaussianSteeringMultimode_RatQ_sub_congr
-- name    : Airr_9SNABH.GaussianSteeringMultimode.RatQ.sub_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:15:17.611053+00:00
-- url     : https://prove2.me/theorems/cf9bced6-a9a4-52b3-95b9-88491662626a
-- title:
--   Sub congr (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.RatQ.sub_congr` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L135-L136

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.RatQ.sub_congr {a b c d : RatQ} (h1 : a ≈ b) (h2 : c ≈ d) : a - c ≈ b - d := by sorry
