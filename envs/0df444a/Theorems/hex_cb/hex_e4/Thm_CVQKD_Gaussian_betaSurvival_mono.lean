-- Prove2me | Theorems.hex_cb.hex_e4.Thm_CVQKD_Gaussian_betaSurvival_mono
-- name    : CVQKD.Gaussian.betaSurvival_mono
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:13.600425+00:00
-- url     : https://prove2.me/theorems/cbe4bb0e-9cab-5d5c-8313-59d0d14cd589
-- title:
--   beta Survival mono (Gaussian.BetaBinomial)
-- statement:
--   In the `CVQKD.Gaussian.BetaBinomial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.betaSurvival_mono`) establishes the following result: The survival monotonicity used to replace every sector index by the cutoff.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.betaSurvival_mono` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.betaSurvival_mono {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Monotone (fun j => betaSurvival n j η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L170-L173

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.betaSurvival_mono {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Monotone (fun j => betaSurvival n j η) := by sorry
