-- Prove2me | Theorems.hex_63.hex_82.Thm_CVQKD_Parallel_Extraction_operator_leftover_hashing
-- name    : CVQKD.Parallel.Extraction.operator_leftover_hashing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:57.664516+00:00
-- url     : https://prove2.me/theorems/6382b0bf-8d91-5f48-ab1f-c2b81dc9f716
-- title:
--   operator leftover hashing (Parallel.Extraction.LeftoverHashing)
-- statement:
--   In the `CVQKD.Parallel.Extraction.LeftoverHashing` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.operator_leftover_hashing`) establishes the following result: Arbitrary-Eve finite-to-infinite theorem with an unnormalized common positive bound. This stronger form removes compressed-reference normalization.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 7 definition bundles and 6 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.operator_leftover_hashing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.operator_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (hh : TwoUniversal p h) (ω : Z → HermitianTC E) (S : HermitianTC E) (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) : secrecyDefect p h ω ≤ (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/LeftoverHashing.lean#L16-L48

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Operator-domination leftover hashing for arbitrary complete complex Hilbert
spaces. No rank restriction, support inverse or trace-class completeness occurs. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Parallel.Extraction.operator_leftover_hashing (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (S : HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by sorry
