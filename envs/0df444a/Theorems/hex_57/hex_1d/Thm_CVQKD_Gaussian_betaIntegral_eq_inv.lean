-- Prove2me | Theorems.hex_57.hex_1d.Thm_CVQKD_Gaussian_betaIntegral_eq_inv
-- name    : CVQKD.Gaussian.betaIntegral_eq_inv
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:54.700017+00:00
-- url     : https://prove2.me/theorems/571d4e95-0f01-5fb3-9f2c-a1496b37c1dc
-- title:
--   beta Integral eq inv (Gaussian.BetaBinomial)
-- statement:
--   In the `CVQKD.Gaussian.BetaBinomial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.betaIntegral_eq_inv`) establishes the following result: Exact complete integer beta integral, derived from imported Bernstein polynomial derivative identities and the fundamental theorem of calculus.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.betaIntegral_eq_inv` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.betaIntegral_eq_inv {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : betaIntegral n j = (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ))⁻¹`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L93-L102

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.betaIntegral_eq_inv {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    betaIntegral n j =
      (((n + j - 3 : ℕ) : ℝ) * ((n + j - 4).choose j : ℝ))⁻¹ := by sorry
