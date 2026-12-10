-- Prove2me | Theorems.hex_7f.hex_e1.Thm_Airr_9SNABH_GaussianSteeringMultimode_finSum_const_one
-- name    : Airr_9SNABH.GaussianSteeringMultimode.finSum_const_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:16:17.043971+00:00
-- url     : https://prove2.me/theorems/7fe1334d-ede1-5414-b50c-ca9ca9aac6d7
-- title:
--   Fin Sum const one (ARR-2026-4A8FSJ64DF9SNABH)
-- statement:
--   Formalized theorem `Airr_9SNABH.GaussianSteeringMultimode.finSum_const_one` from **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L292-L299

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.finSum_const_one : ∀ (n : Nat), finSum n (fun _ => (1 : RatQ)) ≈ RatQ.ofInt (n : Int) := by sorry
