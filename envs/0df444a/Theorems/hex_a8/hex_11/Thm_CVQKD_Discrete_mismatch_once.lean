-- Prove2me | Theorems.hex_a8.hex_11.Thm_CVQKD_Discrete_mismatch_once
-- name    : CVQKD.Discrete.mismatch_once
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:19.030076+00:00
-- url     : https://prove2.me/theorems/a8112f46-e4e5-5305-9df0-219ea29c5981
-- title:
--   mismatch once (Discrete.Matching.ErrorBranch)
-- statement:
--   In the `CVQKD.Discrete.Matching.ErrorBranch` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.mismatch_once`) establishes the formalized property **mismatch once** within the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.mismatch_once` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.mismatch_once (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key) (ρ : Z × Z → HermitianTC E) (hρ : ∀ i, Positive (ρ i)) : (1/2:ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤ mismatchMass ρ + secrecyDefect p h (bobMarginal (matching ρ))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/ErrorBranch.lean#L73-L97

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
omit [SeparableSpace E]

theorem CVQKD.Discrete.mismatch_once (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key)
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ i, Positive (ρ i)) :
    (1/2:ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      mismatchMass ρ + secrecyDefect p h (bobMarginal (matching ρ)) := by sorry
