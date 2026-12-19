-- Prove2me | Theorems.hex_cd.hex_f5.Thm_CVQKD_Parallel_Extraction_hashDeviation_eq
-- name    : CVQKD.Parallel.Extraction.hashDeviation_eq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:57.150959+00:00
-- url     : https://prove2.me/theorems/cdf52668-b2e5-51ef-a1eb-8da4be0a32f9
-- title:
--   hash Deviation eq (Parallel.Extraction.Collision)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Collision` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.hashDeviation_eq`) establishes the formalized property **hash Deviation eq** within the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification framework.
--
--   Module context: Exact two-universal collision algebra in a real inner-product space. Its positive Gram-pair premise will be proved for the whitened PSD matrices.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.hashDeviation_eq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.hashDeviation_eq (h : Z → K) (x : Z → V) (k : K) : hashDeviation h x k = pushforward h x k - (Fintype.card K : ℝ)⁻¹ • ∑ z, x z`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Collision.lean#L38-L46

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

theorem CVQKD.Parallel.Extraction.hashDeviation_eq (h : Z → K) (x : Z → V) (k : K) :
    hashDeviation h x k = pushforward h x k -
      (Fintype.card K : ℝ)⁻¹ • ∑ z, x z := by sorry
