-- Prove2me | Theorems.hex_5f.hex_03.Thm_CVQKD_Parallel_Extraction_collision_bound
-- name    : CVQKD.Parallel.Extraction.collision_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:58.098632+00:00
-- url     : https://prove2.me/theorems/5f0378fa-bdf1-51b9-b56a-d29902798f44
-- title:
--   collision bound (Parallel.Extraction.Collision)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Collision` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.collision_bound`) establishes the following result: Two-universality suppresses precisely the off-diagonal positive pairings.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.collision_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.collision_bound [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h) (x : Z → V) (hx : ∀ z z', 0 ≤ ⟪x z, x z'⟫) : (∑ f, p f * ∑ k, ‖hashDeviation (h f) x k‖ ^ 2) ≤ ∑ z, ‖x z‖ ^ 2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Collision.lean#L74-L108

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

theorem CVQKD.Parallel.Extraction.collision_bound [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h) (x : Z → V)
    (hx : ∀ z z', 0 ≤ ⟪x z, x z'⟫) :
    (∑ f, p f * ∑ k, ‖hashDeviation (h f) x k‖ ^ 2) ≤ ∑ z, ‖x z‖ ^ 2 := by sorry
