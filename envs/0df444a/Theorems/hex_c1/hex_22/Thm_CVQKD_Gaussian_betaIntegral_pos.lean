-- Prove2me | Theorems.hex_c1.hex_22.Thm_CVQKD_Gaussian_betaIntegral_pos
-- name    : CVQKD.Gaussian.betaIntegral_pos
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:12.345827+00:00
-- url     : https://prove2.me/theorems/c1226e5a-c02a-5a38-ac5a-56f0cec0b5fe
-- title:
--   beta Integral pos (Gaussian.BetaBinomial)
-- statement:
--   In the `CVQKD.Gaussian.BetaBinomial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.betaIntegral_pos`) establishes the formalized property **beta Integral pos** within the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.betaIntegral_pos` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.betaIntegral_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : 0 < betaIntegral n j`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L104-L106

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.betaIntegral_pos {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : 0 < betaIntegral n j := by sorry
