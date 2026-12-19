-- Prove2me | Theorems.hex_ae.hex_bf.Thm_CVQKD_Parallel_Extraction_finite_leftover_hashing
-- name    : CVQKD.Parallel.Extraction.finite_leftover_hashing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:14.88294+00:00
-- url     : https://prove2.me/theorems/aebf22e9-0c0f-599d-9554-5de8eea55083
-- title:
--   finite leftover hashing (Parallel.Extraction.Finite)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Finite` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.finite_leftover_hashing`) establishes the following result: Genuine Hermitian trace-norm finite endpoint, with an arbitrary common positive bound S. Neither S nor the accepted state is renormalized.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 6 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.finite_leftover_hashing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.finite_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h) (ω : Z → HermitianTC (EuclideanSpace ℂ I)) (S : HermitianTC (EuclideanSpace ℂ I)) (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) : secrecyDefect p h ω ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Finite.lean#L94-L125

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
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
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Parallel.Extraction.finite_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC (EuclideanSpace ℂ I)) (S : HermitianTC (EuclideanSpace ℂ I))
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by sorry
