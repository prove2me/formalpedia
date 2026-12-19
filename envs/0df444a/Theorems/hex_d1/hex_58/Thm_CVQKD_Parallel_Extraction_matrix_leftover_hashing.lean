-- Prove2me | Theorems.hex_d1.hex_58.Thm_CVQKD_Parallel_Extraction_matrix_leftover_hashing
-- name    : CVQKD.Parallel.Extraction.matrix_leftover_hashing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:10.118408+00:00
-- url     : https://prove2.me/theorems/d158ab00-0a48-570e-a9ab-572198ed7ff5
-- title:
--   matrix leftover hashing (Parallel.Extraction.Finite)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Finite` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.matrix_leftover_hashing`) establishes the following result: Stronger finite matrix form: no normalization or mass cap is needed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 5 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.matrix_leftover_hashing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.matrix_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h) (A : Z → HermitianMat I ℂ) (S : HermitianMat I ℂ) (hA : ∀ z, 0 ≤ A z) (hS : 0 ≤ S) (hAS : ∀ z, A z ≤ S) : (∑ f, p f * ∑ k, (hashDeviation (h f) A k).mat.traceNorm) ≤ Real.sqrt ((Fintype.card K : ℝ) * S.trace * ∑ z, (A z).trace)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Finite.lean#L15-L77

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Exact finite-dimensional operator-domination leftover hashing.
The common positive bound is unnormalized and may be singular. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F I : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]

theorem CVQKD.Parallel.Extraction.matrix_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (A : Z → HermitianMat I ℂ) (S : HermitianMat I ℂ)
    (hA : ∀ z, 0 ≤ A z) (hS : 0 ≤ S) (hAS : ∀ z, A z ≤ S) :
    (∑ f, p f * ∑ k, (hashDeviation (h f) A k).mat.traceNorm) ≤
      Real.sqrt ((Fintype.card K : ℝ) * S.trace * ∑ z, (A z).trace) := by sorry
