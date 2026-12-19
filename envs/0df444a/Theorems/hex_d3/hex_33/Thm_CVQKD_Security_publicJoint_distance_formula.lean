-- Prove2me | Theorems.hex_d3.hex_33.Thm_CVQKD_Security_publicJoint_distance_formula
-- name    : CVQKD.Security.publicJoint_distance_formula
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:06.181694+00:00
-- url     : https://prove2.me/theorems/d333a93f-64b7-5b0b-b47a-71a7092d48b6
-- title:
--   public Joint distance formula (Security.PublicKeys)
-- statement:
--   In the `CVQKD.Security.PublicKeys` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJoint_distance_formula`) establishes the formalized property **public Joint distance formula** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Common public hashing of the actual pair of raw strings. Every finite public record may remain inside the arbitrary retained Hilbert block E.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJoint_distance_formula` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJoint_distance_formula (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) : (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ = ∑ f, p f * ((1 / 2 : ℝ) * ‖diagonalAssembly (pairHash (h f) ρ) - diagonalAssembly (correlatedIdeal (pairHash (h f) ρ))‖)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/PublicKeys.lean#L154-L167

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [DecidableEq Z]

theorem CVQKD.Security.publicJoint_distance_formula (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    (1 / 2 : ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ =
      ∑ f, p f * ((1 / 2 : ℝ) * ‖diagonalAssembly (pairHash (h f) ρ) -
        diagonalAssembly (correlatedIdeal (pairHash (h f) ρ))‖) := by sorry
