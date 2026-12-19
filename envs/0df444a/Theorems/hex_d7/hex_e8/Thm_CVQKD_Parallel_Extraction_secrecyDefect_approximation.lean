-- Prove2me | Theorems.hex_d7.hex_e8.Thm_CVQKD_Parallel_Extraction_secrecyDefect_approximation
-- name    : CVQKD.Parallel.Extraction.secrecyDefect_approximation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:18.433068+00:00
-- url     : https://prove2.me/theorems/d7e89522-4a32-583e-a30b-8b2d9a241f87
-- title:
--   secrecy Defect approximation (Parallel.Extraction.Blocks)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Blocks` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.secrecyDefect_approximation`) establishes the following result: Hash the same two inputs with the same independent seed; approximation cost is the pre-hashing unhalved distance, with constant exactly one.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.secrecyDefect_approximation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.secrecyDefect_approximation [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (x y : Z → V) : secrecyDefect p h x ≤ secrecyDefect p h y + blockNorm (fun z => x z - y z)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Blocks.lean#L145-L158

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks

noncomputable section
/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem CVQKD.Parallel.Extraction.secrecyDefect_approximation [Nonempty K] (p : F → ℝ)
    (hp : ProbabilityWeights p) (h : F → Z → K) (x y : Z → V) :
    secrecyDefect p h x ≤ secrecyDefect p h y + blockNorm (fun z => x z - y z) := by sorry
