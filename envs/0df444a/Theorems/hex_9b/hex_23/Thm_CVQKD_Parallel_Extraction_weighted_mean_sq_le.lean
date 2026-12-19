-- Prove2me | Theorems.hex_9b.hex_23.Thm_CVQKD_Parallel_Extraction_weighted_mean_sq_le
-- name    : CVQKD.Parallel.Extraction.weighted_mean_sq_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.927718+00:00
-- url     : https://prove2.me/theorems/9b2385cd-e1d4-55ca-8b5d-d169979d7607
-- title:
--   weighted mean sq le (Parallel.Extraction.Collision)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Collision` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.weighted_mean_sq_le`) establishes the following result: Weighted Cauchy-Schwarz, including zero seed probabilities.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.weighted_mean_sq_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.weighted_mean_sq_le (p : F → ℝ) (hp : ProbabilityWeights p) (d : F → ℝ) : (∑ f, p f * d f) ^ 2 ≤ ∑ f, p f * (d f) ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Collision.lean#L110-L119

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision

noncomputable section
/-! Exact two-universal collision algebra in a real inner-product space.
Its positive Gram-pair premise will be proved for the whitened PSD matrices. -/
open scoped BigOperators RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
omit [Fintype Z] [Fintype K] [DecidableEq K]

theorem CVQKD.Parallel.Extraction.weighted_mean_sq_le (p : F → ℝ) (hp : ProbabilityWeights p) (d : F → ℝ) :
    (∑ f, p f * d f) ^ 2 ≤ ∑ f, p f * (d f) ^ 2 := by sorry
