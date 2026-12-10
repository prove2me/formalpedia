-- Prove2me | Theorems.hex_94.hex_2e.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_delta_right
-- name    : Airr_9SNABH.GaussianSteeringMultimode.finSum_delta_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:35.46596+00:00
-- url     : https://prove2.me/theorems/942e16a5-7922-5a61-9fef-0193ff6d0eb8
-- title:
--   Fin Sum delta right (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.finSum_delta_right` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L301-L339

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.finSum_delta_right : ∀ {n : Nat} (j : Fin n) (f : Fin n → RatQ),
    finSum n (fun i => if i = j then f i else 0) ≈ f j := by sorry
