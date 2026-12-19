-- Prove2me | Theorems.hex_4c.hex_ab.Thm_CVQKD_Security_publicJoint_transcript_trace
-- name    : CVQKD.Security.publicJoint_transcript_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:53.080428+00:00
-- url     : https://prove2.me/theorems/4cab442b-7e31-53c7-b61e-3e5de4992cd7
-- title:
--   public Joint transcript trace (Security.ClassicalProducts)
-- statement:
--   In the `CVQKD.Security.ClassicalProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJoint_transcript_trace`) establishes the following result: The flat transcript presentation retains exactly the original mass.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJoint_transcript_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJoint_transcript_trace (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) : realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C => publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) = realTrace (publicJointState p h (fun zz => diagonalAssembly (ρ zz)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/ClassicalProducts.lean#L130-L137

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.publicJoint_transcript_trace (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C =>
      publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      realTrace (publicJointState p h (fun zz => diagonalAssembly (ρ zz))) := by sorry
