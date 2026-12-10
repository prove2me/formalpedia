-- Prove2me | Theorems.hex_ad.hex_96.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_add
-- name    : Airr_9SNABH.GaussianSteeringMultimode.finSum_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:05.267275+00:00
-- url     : https://prove2.me/theorems/ad9695a5-c9d9-54d6-ae62-7b39bfeffd67
-- title:
--   Fin Sum add (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.finSum_add` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L240-L256

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.finSum_add : ∀ (n : Nat) (f g : Fin n → RatQ),
    finSum n (fun i => f i + g i) ≈ finSum n f + finSum n g := by sorry
